// Exact replay of minors of concatenated exterior-power orbit matrices.
// c++ -std=c++17 -O3 code/orbit_verify.cpp -o build/orbit-check
// Optional macOS build adds -DTR31_ACCELERATE -framework Accelerate.
// Input is a whitespace-separated stream of cases until EOF. A case begins
// with a n r m det, then r blocks of c, c increasing-subset masks (in the
// requested column order), and an invertible n by n row-major matrix.
// The last 2m integers are the selected row and column lists. Ambient rows
// are indexed by increasing numeric mask. Indices start at zero.
//
// No search code is used. The finite field reader and elimination routines
// through determinant() are shared verbatim with the independent verify.cpp.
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

constexpr int max_n = 26, max_a = 10;
using Tuple = std::array<int, max_a>;
using Matrix = std::array<int, max_n*max_n>;
using Binom = std::array<std::array<u32, max_a+1>, max_n+1>;
constexpr Binom choose = [] {
    Binom b{};
    b[0][0] = 1;
    for (int n=1; n<=max_n; n++) {
        b[n][0] = 1;
        for (int j=1; j<=max_a; j++) b[n][j] = b[n-1][j] + b[n-1][j-1];
    }
    return b;
}();

// In increasing integer order, masks with top bit s start at C(s,k).
// Iterating this identity gives rank(I) = sum_{j=0}^{k-1} C(I[j],j+1).
Tuple unrank(u32 index, int n, int k) {
    Tuple result{};
    for (int j=k; j>0; --j) {
        --n;
        while (choose[n][j] > index) --n;
        result[j-1] = n;
        index -= choose[n][j];
    }
    return result;
}

Tuple unpack(u32 mask, int n) {
    Tuple result{};
    int j = 0;
    for (int i=0; i<n; ++i)
        if (mask & (1u<<i)) result[j++] = i;
    return result;
}

template<typename T>
bool distinct(vector<T> values) {
    std::sort(values.begin(), values.end());
    return std::adjacent_find(values.begin(), values.end()) == values.end();
}

struct Block {
    vector<u32> masks;
    Matrix g{};
    u64 first = 0;
    // Pair of column mask and position in the m by m minor.
    vector<std::pair<u32, int>> requested;
};

Block read_block(int n, int a, u64 first) {
    Block b;
    b.first = first;
    const int count = int(read(std::cin, 0, choose[n][a], "block size"));
    b.masks.resize(count);
    for (auto& mask : b.masks) {
        mask = u32(read(std::cin, 1, (1u<<n)-1, "mask"));
        int bits = 0;
        for (u32 x=mask; x; x &= x-1) ++bits;
        check(bits == a, "wrong mask weight");
    }
    check(distinct(b.masks), "duplicate block mask");
    for (int i=0; i<n*n; ++i) b.g[i] = int(read(std::cin, 0, q-1, "matrix entry"));
    Matrix scratch = b.g;
    check(pivots(scratch.data(), n, n) != 0, "singular transformation");
    return b;
}

// Expanding along the last column needs all the minors on the k-1 earlier
// columns. For a row tuple I, encode each cofactor by the removed row and
// the rank of I with that row deleted. The sign only depends on its position.
void append_cofactors(vector<u32>& plan, const Tuple& I, int k) {
    for (int omit=0; omit<k; ++omit) {
        u32 rank = 0;
        int slot = 0;
        for (int j=0; j<k; ++j) {
            if (j != omit) rank += choose[I[j]][++slot];
        }
        plan.push_back((rank<<5) | u32(I[omit]));
    }
}

template<int k>
void expand(const vector<u32>& plan, const u32* old, u32* out, const int* col) {
    // At most 10 * 251 * 250 per entry, including the signs.
    for (size_t j=0; j<plan.size(); j+=k) {
        u32 sum = 0;
        for (int i=0; i<k; i++) {
            const u32 term = plan[j+i];
            const u32 g = col[term & 31];
            sum += old[term >> 5] * (((k-1-i)&1) ? q-g : g);
        }
        *out++ = sum % q;
    }
}

using Expansion = void(*)(const vector<u32>&, const u32*, u32*, const int*);
constexpr Expansion expansion[max_a+1] = {
    nullptr, expand<1>, expand<2>, expand<3>, expand<4>, expand<5>,
    expand<6>, expand<7>, expand<8>, expand<9>, expand<10>
};

class Entries {
    const int n, a, m;
    vector<Tuple> rows;
    bool recursive;
    std::array<vector<u32>, max_a+1> plans;
    std::array<vector<u32>, max_a+1> values;
public:
    Entries(int n_, int a_, const vector<u32>& ids)
      : n(n_), a(a_), m(int(ids.size())) {
        rows.reserve(m);
        for (u32 id : ids) rows.push_back(unrank(id, n, a));
        // With very few selected rows in a large format, computing only
        // the requested entries by ordinary elimination is cheaper.
        u64 cost = 0;
        for (int k=1; k<a; ++k) cost += k*choose[n][k];
        recursive = cost <= 32ULL*a*m;
        if (!recursive) return;
        values[0] = {1};
        for (int k=1; k<=a; ++k) {
            u32 len = k==a ? u32(m) : choose[n][k];
            values[k].resize(len);
            plans[k].reserve(size_t(len)*k);
            for (u32 i=0; i<len; ++i)
                append_cofactors(plans[k], k==a ? rows[i] : unrank(i,n,k), k);
        }
    }

    void generate(Block& b, vector<Cell>& transposed) {
        if (b.requested.empty()) return;
        if (!recursive) {
            int scratch[max_a*max_a];
            for (const auto& [mask,pos] : b.requested) {
                const Tuple J = unpack(mask,n);
                Cell* dest = transposed.data() + size_t(m)*pos;
                for (const auto& I : rows) {
                    for (int i=0; i<a; ++i)
                        for (int j=0; j<a; ++j)
                            scratch[i*a+j] = b.g[I[i]*n+J[j]];
                    *dest++ = pivots(scratch,a,a);
                }
            }
            return;
        }
        // Lexicographic order of the underlying tuples keeps common column
        // prefixes together. The output goes to the original positions.
        std::sort(b.requested.begin(), b.requested.end(), [](auto x, auto y) {
            const u32 diff = x.first ^ y.first;
            return (x.first & (diff & (0u-diff))) != 0;
        });
        Matrix gt{};
        for (int j=0; j<n; ++j)
            for (int i=0; i<n; ++i) gt[j*n+i] = b.g[i*n+j];
        Tuple prev{};
        prev[0] = -1;
        for (const auto& [mask, pos] : b.requested) {
            const Tuple J = unpack(mask,n);
            int common = 0;
            while (common<a && J[common]==prev[common]) ++common;
            for (int k=common+1; k<=a; ++k) {
                expansion[k](plans[k], values[k-1].data(), values[k].data(), gt.data()+J[k-1]*n);
            }
            std::copy(values[a].begin(), values[a].end(), transposed.data()+size_t(m)*pos);
            prev = J;
        }
    }
};

void verify_case() {
    const int a = int(read(std::cin,1,max_a,"exterior degree"));
    const int n = int(read(std::cin,a,max_n,"dimension"));
    const int r = int(read(std::cin,0,std::numeric_limits<int>::max(),"block count"));
    const int m = int(read(std::cin,0,choose[n][a],"minor order"));
    const int residue = int(read(std::cin,1,q-1,"determinant"));
    vector<Block> blocks;
    u64 total = 0;
    for (int i=0; i<r; ++i) {
        auto block = read_block(n,a,total);
        total += block.masks.size();
        if (!block.masks.empty()) blocks.push_back(std::move(block));
    }
    check(total >= u64(m), "insufficient columns");
    vector<u32> rows(m);
    for (auto& id : rows) id = u32(read(std::cin,0,choose[n][a]-1,"row index"));
    check(distinct(rows), "duplicate row index");
    vector<u64> cols(m);
    for (int i=0; i<m; ++i) {
        const u64 j = read(std::cin,0,total-1,"column index");
        cols[i] = j;
        auto it = std::upper_bound(blocks.begin(),blocks.end(),j,
            [](u64 index, const Block& b) { return index < b.first; });
        --it;
        it->requested.emplace_back(it->masks[j-it->first], i);
    }
    check(distinct(cols), "duplicate column index");
    // Storing columns contiguously computes the transpose, preserving det.
    vector<Cell> transposed(size_t(m)*m);
    Entries fill(n,a,rows);
    for (auto& block : blocks) fill.generate(block, transposed);
    const int result = determinant(transposed, m);
    check(result == residue, "determinant is " + std::to_string(result) +
          ", claimed " + std::to_string(residue));
    std::cout << "OK " << a << " " << n << " " << r << " " << m << " "
              << result << std::endl;
}
} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    size_t count = 0;
    try {
        for (;;) {
            std::cin >> std::ws;
            if (std::cin.bad()) throw std::runtime_error("read error");
            if (std::cin.eof()) break;
            ++count;
            verify_case();
        }
    } catch (const std::exception& error) {
        std::cerr << "FAIL case " << count << ": " << error.what() << std::endl;
        return 1;
    }
}
