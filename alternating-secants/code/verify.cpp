// Independently replay a selected integer Jacobian minor over F_251.
// Portable: c++ -O3 -std=c++17 code/verify.cpp -o verify
// Optional Arm NEON integer dot products: add -DTR31_ARM_DOT
// Optional macOS BLAS: add -DTR31_ACCELERATE -framework Accelerate
// Usage: ./verify certificate.txt [certificate2.txt ...]
//
// The file gives p n t h1 h2 h3 m det, then t records (tag, n*p entries
// of X in row-major order), then m distinct row and m distinct column
// indices. Rows are in lexicographic order on increasing p-tuples that
// meet each of the nonempty consecutive blocks of sizes h1,h2,h3.
// An extended header reads -4 p n t h1 h2 h3 h4 m det for four blocks.
// Mixed records use -5 (four widths) or -6 (five widths for degree five)
// and include a frame kind immediately after the tag.
// Column (plane*p+slot)*n+e replaces column slot by coordinate vector e.
// Indices start at zero. A nonzero tag means X vanishes on that block
// and only replacement coordinates inside that block are allowed.
//
// This program validates a nonzero lower bound, independent of any
// interpretation as the expected dimension or an exceptional rank.
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef TR31_ACCELERATE
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#endif
#if defined(TR31_ARM_DOT)
#if !defined(__ARM_FEATURE_DOTPROD) || defined(TR31_ACCELERATE)
#error "TR31_ARM_DOT requires Arm dot products and the integer backend"
#endif
#include <arm_neon.h>
#endif

namespace {
using std::size_t;
using std::vector;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
constexpr int q = 251;
constexpr int width = 256;
static_assert(250 + width * 250 * 250 < (1 << 24));
#ifdef TR31_ACCELERATE
using Cell = float;
static_assert(std::numeric_limits<Cell>::radix == 2 && std::numeric_limits<Cell>::digits >= 24);
#else
using Cell = u32;
#endif

void check(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

const std::array<int, q> inverse = [] {
    std::array<int, q> x{};
    for (int i = 1; i < q; i++) {
        for (int j = 1; j < q; j++) if (i * j % q == 1) x[i] = j;
        check(x[i] != 0, "failed finite field check");
    }
    return x;
}();

u64 read(std::istream& file, u64 lo, u64 hi, const char* field) {
    std::string s;
    u64 x = 0;
    if (!(file >> s)) throw std::runtime_error(std::string("missing ") + field);
    const auto end = s.data() + s.size();
    auto result = std::from_chars(s.data(), end, x);
    if (result.ec != std::errc() || result.ptr != end || x < lo || x > hi)
        throw std::runtime_error(std::string("invalid ") + field);
    return x;
}

// Count completions of each prefix by dynamic programming on the suffix
// length, slots still to fill and mask of blocks still to be hit. This
// unranking procedure does not depend on a discovery program's traversal.
class Rows {
    int n, p, need = 0;
    vector<int> bit;
    vector<std::array<u64, 32>> count;
    u64& at(int first, int slots, int mask) {
        return count[size_t(first) * (p + 1) + slots][mask];
    }
public:
    Rows(int n_, int p_, const std::array<int, 6>& h)
        : n(n_), p(p_), bit(n), count(size_t(n+1) * (p+1)) {
        int e = 0;
        for (int i = 1; i <= 5; i++)
            for (int j = 0; j < h[i]; j++) {
                bit[e++] = 1 << (i-1);
                need |= 1 << (i-1);
            }
        for (int a = 0; a <= n; a++) at(a,0,0) = 1;
        for (int a = n-1; a >= 0; a--)
            for (int b = 1; b <= p; b++)
                for (int mask = 0; mask < 32; mask++) {
                    u64 take = at(a+1,b-1,mask & ~bit[a]);
                    u64 skip = at(a+1,b,mask);
                    check(take <= std::numeric_limits<u64>::max() - skip, "too many subsets");
                    at(a,b,mask) = take + skip;
                }
    }
    u64 total() { return at(0,p,need); }
    bool in_block(int e, int tag) const { return tag && bit[e] == (1 << (tag-1)); }
    vector<int> unrank(u64 r) {
        vector<int> tuple;
        int remaining = p, mask = need;
        for (int e = 0; e < n && remaining; e++) {
            u64 take = at(e+1,remaining-1,mask & ~bit[e]);
            if (r >= take) r -= take;
            else {
                tuple.push_back(e);
                remaining--;
                mask &= ~bit[e];
            }
        }
        check(!remaining && !mask && !r, "row out of range");
        return tuple;
    }
};

// Product of pivots with sign for a square matrix, or a nonzero value
// for an n by p matrix of full column rank. The input is scratch space.
int pivots(int* x, int n, int p) {
    int product = 1;
    for (int k = 0; k < p; k++) {
        int r = k;
        while (r < n && !x[r*p+k]) r++;
        if (r == n) return 0;
        if (r != k) {
            for (int j = k; j < p; j++) std::swap(x[k*p+j], x[r*p+j]);
            product = q - product;
        }
        int a = x[k*p+k];
        product = product * a % q;
        for (int i = k+1; i < n; i++) {
            int mult = (q - x[i*p+k]) * inverse[a] % q;
            for (int j = k+1; j < p; j++) x[i*p+j] = (x[i*p+j] + mult*x[k*p+j]) % q;
        }
    }
    return product;
}

// Cofactor evaluation, with explicit formulas for the common sizes.
int cofactor(const int* x, const vector<int>& tuple, int omit_row, int slot, int* work) {
    const int p = static_cast<int>(tuple.size());
    int len = 0;
    for (int i = 0; i < p; i++) if (i != omit_row)
        for (int j = 0; j < p; j++) if (j != slot)
            work[len++] = x[tuple[i]*p+j];
    int v;
    if (p == 3) v = work[0]*work[3] - work[1]*work[2];
    else if (p == 4) {
        v = work[0] * (work[4]*work[8] - work[5]*work[7])
          - work[1] * (work[3]*work[8] - work[5]*work[6])
          + work[2] * (work[3]*work[7] - work[4]*work[6]);
    } else v = pivots(work, p-1, p-1);
    if ((omit_row + slot) % 2) v = -v;
    return (v % q + q) % q;
}

#ifdef TR31_ARM_DOT
#include "product_arm.h"
#endif

// Add (or assign) an r by k times k by c product, k <= width. Each
// factor and the optional addend is a nonnegative residue <= 250.
// All products and partial sums are exact integers below 2^24, including
// in binary32 implementations using ordinary dot products in any order.
void product(int r, int c, int k, const Cell* a, const Cell* b, int ldb,
             Cell* result, int stride, bool add) {
    if (!r || !c) return;
#ifdef TR31_ACCELERATE
    cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, r, c, k, 1.0f,
                a, k, b, ldb, add ? 1.0f : 0.0f, result, stride);
#elif defined(TR31_ARM_DOT)
    dot_product(r,c,k,a,b,ldb,result,stride,add);
#else
    // Small tiles keep the right factor in cache on the portable path.
    for (int start = 0; start < c; start += 256) {
        int last = std::min(c, start + 256);
        for (int i = 0; i < r; i++) {
            Cell* z = result + size_t(i)*stride;
            if (!add) std::fill(z + start, z + last, 0);
            for (int l = 0; l < k; l++) {
                const Cell* y = b + size_t(l)*ldb;
                Cell x = a[size_t(i)*k+l];
                if (x)
                    for (int j = start; j < last; j++) z[j] += x * y[j];
            }
        }
    }
#endif
    for (int i = 0; i < r; i++) {
        Cell* row = result + size_t(i)*stride;
        for (int j = 0; j < c; j++) row[j] = u32(row[j]) % q;
    }
}

// Blocked Gaussian elimination. The panel stores the additive
// multipliers below its diagonal. Its row swaps are applied immediately
// to the right-hand side. Other row operations on that side are batched.
int determinant(vector<Cell>& matrix, int n) {
    int det = 1;
    for (int first = 0; first < n; first += width) {
        const int rows = n - first, k = std::min(width,rows), tail = rows-k;
        vector<Cell> panel(size_t(rows)*k), transform(k*k), upper(size_t(k)*tail);
        auto left = [&](int i) { return panel.data() + size_t(i)*k; };
        auto right = [&](int i) { return matrix.data() + size_t(first+i)*n + first+k; };
        for (int i = 0; i < rows; i++) std::copy_n(right(i)-k,k,left(i));
        for (int j = 0; j < k; j++) {
            int pivot = j;
            while (pivot < rows && u32(left(pivot)[j]) % q == 0) pivot++;
            if (pivot == rows) return 0;
            if (pivot != j) {
                det = q-det;
                std::swap_ranges(left(j),left(j)+k,left(pivot));
                std::swap_ranges(right(j),right(j)+tail,right(pivot));
            }
            Cell* top = left(j);
            for (int b = j; b < k; b++) top[b] = u32(top[b]) % q;
            det = det * int(top[j]) % q;
            const u32 neg_inv = q - inverse[int(top[j])];
            for (int i = j+1; i < rows; i++) {
                Cell* row = left(i);
                Cell mult = (u32(row[j]) % q) * neg_inv % q;
                row[j] = mult;
                for (int b = j+1; b < k; b++) row[b] += mult * top[b];
            }
        }
        if (!tail) break;
        // The top k updated right rows U satisfy U = R + L U,
        // with L strictly lower triangular. Form (I-L)^(-1) row by row.
        for (int i = 0; i < k; i++) {
            Cell* current = transform.data() + i*k;
            current[i] = 1;
            for (int j = 0; j < i; j++)
                for (int b = 0; b <= j; b++)
                    current[b] += left(i)[j] * transform[j*k+b];
            for (int b = 0; b < i; b++) current[b] = u32(current[b]) % q;
        }
        product(k,tail,k,transform.data(),right(0),n,upper.data(),tail,false);
        product(tail,tail,k,left(k),upper.data(),tail,right(k),n,true);
    }
    return det;
}

struct Column { int plane, slot, position; };

void verify(const std::string& path) {
    auto start = std::chrono::steady_clock::now();
    std::ifstream input(path);
    check(bool(input), "cannot open file");
    int blocks = 3;
    bool mixed = false;
    input >> std::ws;
    if (input.peek() == '-') {
        std::string format;
        input >> format;
        mixed = (format == "-5" || format == "-6");
        check(mixed || format == "-4", "unrecognized format marker");
        blocks = format == "-6" ? 5 : 4;
    }
    const int p = int(read(input,3,64,"p"));
    const int n = int(read(input,(mixed && p==3)?5:2*p,4096,"n"));
    const int t = int(read(input,1,std::numeric_limits<int>::max()/(p*n),"t"));
    std::array<int,6> h{}, counts{};
    int used = 0;
    for (int i = 1; i <= blocks; i++) {
        h[i] = int(read(input,0,n-used,"block size"));
        used += h[i];
    }
    if (blocks == 5) {
        check(p == 5, "five-width records require degree five");
        for (int i=1; i<=5; ++i)
            check(h[i]==0 || ((h[i]==5 || (i==5 && h[i]<=5)) && (i==1 || h[i-1]==5)),
                  "invalid quintic block widths");
    } else if (mixed && p==3) {
        check(!h[4] && (!h[3] || h[2]) && (!h[2] || h[1]), "invalid cubic block widths");
    } else if (mixed) {
        check(p == 4, "mixed records require degree three or four");
        for (int i=1; i<=4; ++i)
            check(h[i]==0 || ((h[i]==8 || (i==4 && h[i] <= 8 && h[i]%2==0)) && (i==1 || h[i-1]==8)), "invalid mixed block widths");
    }
    Rows rows(n,p,h);
    const int raw_cols = t*p*n;
    const int m = int(read(input,1,std::min<u64>(raw_cols,rows.total()),"minor order"));
    const int expected_det = int(read(input,1,q-1,"determinant"));
    vector<vector<int>> planes;
    vector<int> tags, kinds;
    int groups[6][4] = {};
    int bound = 0;
    for (int l = 0; l < t; l++) {
        int tag = int(read(input,0,blocks,"tag"));
        check(!tag || h[tag] > 0,"tag names empty block");
        const int kind = mixed ? int(read(input,0,p==3?3:2,"kind")) : 0;
        const int carrier = kind>=2 ? kind-1 : 0;
        check(!carrier || (h[carrier] && tag != carrier),"carrier requires a different nonempty block");
        ++groups[tag][kind];
        kinds.push_back(kind);
        tags.push_back(tag);
        counts[tag]++;
        if (kind==1) bound += tag ? h[tag] : n-p+1;
        else if (carrier) bound += tag ? (p-1)*h[tag] :
                p*(n-p)+1-(n-h[carrier]-p+1);
        else bound += tag ? p*h[tag] : p*(n-p)+1;
        vector<int> x(n*p);
        for (int e = 0; e < n; e++)
            for (int j = 0; j < p; j++) {
                x[e*p+j] = int(read(input,0,q-1,"entry"));
                check(!rows.in_block(e,tag) || !x[e*p+j],"tagged plane violates zero constraints");
            }
        if (carrier) {
            bool transverse = false;
            for (int e=0;e<n;e++) if (rows.in_block(e,carrier)) {
                for (int j=0;j<p-1;j++) check(!x[e*p+j],"invalid carrier support");
                transverse |= x[e*p+p-1]!=0;
            }
            check(transverse,"carrier lacks transverse column");
        }
        planes.push_back(x);
        // A frame supplies polynomial replacement columns, even at singular
        // specializations. For tagged cubic carriers with fewer than two
        // available coordinates the first pair necessarily drops rank.
        if (!(p==3 && carrier && tag && n-h[carrier]-h[tag]<2))
            check(pivots(x.data(),n,p) != 0,"plane does not have full column rank");
    }
    check(m <= bound,"order exceeds tangent dimension bound");
    vector<u64> row_ids(m);
    for (auto& id : row_ids) id = read(input,0,rows.total()-1,"row index");
    auto sorted = row_ids;
    std::sort(sorted.begin(),sorted.end());
    check(std::adjacent_find(sorted.begin(),sorted.end()) == sorted.end(),"duplicate row");
    vector<vector<Column>> by_coord(n);
    vector<bool> seen(raw_cols);
    for (int j = 0; j < m; j++) {
        const int id = int(read(input,0,raw_cols-1,"column index"));
        check(!seen[id],"duplicate column");
        seen[id] = true;
        const int l = id / n / p, slot = (id/n) % p, e = id % n;
        check(!tags[l] || rows.in_block(e,tags[l]),"invalid replacement coordinate for tag");
        if (kinds[l]==1) check(slot==p-1,"invalid partial replacement");
        if (kinds[l]>=2 && slot==p-1)
            check(!tags[l] && rows.in_block(e,kinds[l]-1),"invalid carrier replacement");
        by_coord[e].push_back({l,slot,j});
    }
    input >> std::ws;
    check(input.eof() && !input.bad(),"trailing data or read error");
    check(size_t(m) <= vector<Cell>().max_size()/size_t(m),"minor too large");
    vector<Cell> matrix(size_t(m)*m);
    vector<int> work(p*p);
    for (int i = 0; i < m; i++) {
        const auto tuple = rows.unrank(row_ids[i]);
        for (int r = 0; r < p; r++)
            for (const auto& c : by_coord[tuple[r]])
                matrix[size_t(i)*m+c.position] =
                    cofactor(planes[c.plane].data(),tuple,r,c.slot,work.data());
    }
    const int actual = determinant(matrix,m);
    check(actual == expected_det, "determinant " + std::to_string(actual) +
          " differs from claimed " + std::to_string(expected_det));
    std::chrono::duration<double> elapsed = std::chrono::steady_clock::now()-start;
    std::cout << "OK " << path << " p=" << p << " n=" << n << " planes=" << t
              << " h=" << h[1];
    for (int i = 2; i <= blocks; i++) std::cout << ',' << h[i];
    std::cout << " tags=" << counts[0];
    for (int i = 1; i <= blocks; i++) std::cout << ',' << counts[i];
    if (mixed) {
        std::cout << " groups=";
        for (int i=0;i<=blocks;i++) for(int j=0;j<(p==3?4:3);j++)
            std::cout << (i||j?",":"") << groups[i][j];
    }
    std::cout << " rows=" << rows.total() << " raw_cols=" << raw_cols
              << " bound=" << bound << " order=" << m << " det=" << actual
              << " seconds=" << elapsed.count() << std::endl;
}
} // namespace

#ifndef TR31_VERIFY_NO_MAIN
int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: verify FILE [FILE ...]\n";
        return 2;
    }
    for (int i = 1; i < argc; i++) {
        try { verify(argv[i]); }
        catch (const std::exception& e) {
            std::cerr << "FAIL " << argv[i] << " " << e.what() << '\n';
            return 1;
        }
    }
}
#endif
