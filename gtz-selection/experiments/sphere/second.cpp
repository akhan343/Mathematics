// Independent replay of the three-dimensional spherical certificate trees.
// Build: c++ -std=c++20 -O3 second.cpp -o second
// Run:   ./second i j k path-to-tree.bin
// No search code, floating-point arithmetic, or lookup of pass/fail records.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace {
using std::array;
using std::max;
using std::min;
using std::vector;
using Int = std::int64_t;
using Big = __int128;
constexpr int places = 48;
constexpr Int base = Int(1) << places;
constexpr Int cap = Int(1) << 60;

std::size_t cursor = 0;
FILE* input = nullptr;
std::uint64_t boxes = 0, faces = 0, forms = 0, joints = 0, refinements = 0;
std::uint64_t redundant = 0;
int deepest = 0;

void verify(bool good, const char* message) {
    if (!good) {
        std::fprintf(stderr, "secondary audit failed after byte %zu: %s\n", cursor, message);
        std::exit(2);
    }
}

int token() {
    int a = std::fgetc(input);
    verify(a != EOF, "tree ended too early");
    ++cursor;
    return a;
}

Int read_fixed(int denominator_bits) {
    std::uint32_t bits = 0;
    for (int i = 0; i < 32; i += 8)
        bits |= std::uint32_t(token()) << i;
    Int signed_value = Int(bits) - ((bits >> 31) ? (Int(1) << 32) : 0);
    return signed_value * (base >> denominator_bits);
}

// Closed intervals on the 2^-48 grid. Checked endpoints leave room for
// intermediate sums. Products and scaled quotients use signed 128 bits.
struct Range {
    Int low = 0, high = 0;
    Range() = default;
    Range(Big left, Big right) {
        verify(-Big(cap) <= left && left <= right && right <= cap, "interval range");
        low = Int(left);
        high = Int(right);
    }
    explicit Range(Big value): Range(value, value) {}
    Int magnitude() const { return max(high, -low); }
};

const Range unit(base);
Range integer(int n) { return Range(Big(base)*n); }
Range operator+(Range x, Range y) { return Range(x.low+y.low, x.high+y.high); }
Range operator-(Range x) { return Range(-x.high, -x.low); }
Range operator-(Range x, Range y) { return x+(-y); }

Range operator*(Range x, Range y) {
    Big a = Big(x.low)*y.low, b = Big(x.high)*y.high;
    Big c = Big(x.high)*y.low, d = Big(x.low)*y.high;
    // C++20 specifies floor for right shifts of signed integers.
    return Range(min(min(a,b),min(c,d)) >> places,
                 (max(max(a,b),max(c,d))+(base-1)) >> places);
}

Range squared(Range x) {
    Range y = x*x;
    return Range(max(Int(0),y.low), y.high);
}

Big floor_over(Big a, Big positive) {
    return a/positive - (a%positive < 0);
}

Range operator/(Range x, Range y) {
    verify(y.low > 0, "denominator sign");
    Big lo = floor_over(Big(x.low)*base, x.low < 0 ? y.low : y.high);
    Big hi = -floor_over(-Big(x.high)*base, x.high < 0 ? y.high : y.low);
    return Range(lo, hi);
}

Range positive_union(Range x, Range y) {
    return Range(min(x.low,y.low), max(x.high,y.high));
}

Range common(Range x, Range y) {
    return Range(max(x.low,y.low), min(x.high,y.high));
}

// Binary bracket for sqrt(a/base), returned on the same fixed grid.
Range radical(Int a) {
    verify(0 <= a && a < 16*base, "root domain");
    Big target = Big(a)*base;
    Int lo = 0, hi = 4*base;
    while (hi-lo > 1) {
        Int guess = (lo+hi)/2;
        if (Big(guess)*guess <= target) lo = guess;
        else hi = guess;
    }
    verify(Big(lo)*lo <= target && Big(hi)*hi > target, "root bracket");
    return Range(lo, hi);
}

const Range five_ninths = integer(5)/integer(9);
using Vec = array<Range, 3>;
using Matrix = array<Vec, 3>;
using Rules = vector<Matrix>;
const Vec ones{unit,unit,unit};

Range scalar(const Vec& a, const Vec& b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}

Vec apply_to(const Matrix& M, const Vec& b) {
    return {scalar(M[0],b),scalar(M[1],b),scalar(M[2],b)};
}

Range contraction(const Matrix& M, const Matrix& N) {
    return scalar(M[0],N[0])+scalar(M[1],N[1])+scalar(M[2],N[2]);
}

Matrix symmetric(const Vec& a, const Vec& b) {
    Matrix M;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j <= i; ++j)
            M[i][j] = M[j][i] = Range(base/2)*(a[i]*b[j]+b[i]*a[j]);
    return M;
}

Matrix operator*(Range x, Matrix M) {
    for (auto& row : M) for (auto& value : row) value = x*value;
    return M;
}

Matrix operator-(Matrix M, const Matrix& N) {
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            M[i][j] = M[i][j]-N[i][j];
    return M;
}

// The remaining direction need not follow the tree's ordering. Resolve
// each orthant by subdivision of upper bounds on a quadratic form. The
// diagonal plus the positive off-diagonal row sum tests strict negativity.
struct Upper {
    Int a,b,c,d,e,f; // aa, bb, cc, ab, ac, bc
    bool excludes() const {
        if ((a & b & c) >= 0) return false;
        Int u = max(Int(0),d), v = max(Int(0),e), w = max(Int(0),f);
        return a+u+v < 0 && b+u+w < 0 && c+v+w < 0;
    }
    bool inactive() const { return (a|b|c|d|e|f) >= 0; }
};

struct Active {
    int count;
    Upper terms[16];
    // At most 6 basic + 7 fourth-row + 1 joint + 1 score inequality.
    bool append(Upper q) {
        if (q.excludes()) return false;
        if (!q.inactive()) {
            verify(count < 16, "direction constraint count");
            terms[count++] = q;
        }
        return true;
    }
};

inline Int between(Int a, Int b) { return (a+b+1) >> 1; }
inline Int center(Int a, Int b, Int c, Int d) { return (a+b+c+d+3) >> 2; }

void subdivide(const Active& current, int depth) {
    verify(current.count && depth < 30, "direction could not be excluded");
    ++refinements;
    deepest = max(deepest, depth+1);
    Active part[4];
    for (auto& p : part) p.count = 0;
    unsigned live = 15;
    for (int j = 0; j < current.count && live; ++j) {
        auto [a,b,c,d,e,f] = current.terms[j];
        // X, Y, Z are values at midpoints of BC, CA, AB respectively.
        // Cross terms are the polar pairings of those midpoints.
        Int X = center(b,f,f,c), Y = center(a,e,e,c), Z = center(a,d,d,b);
        Int XY = center(c,d,e,f), YZ = center(a,d,e,f), XZ = center(b,d,e,f);
        if ((live&1) && !part[0].append({a,Y,Z,between(a,e),between(a,d),YZ})) live &= ~1u;
        if ((live&2) && !part[1].append({b,Z,X,between(b,d),between(b,f),XZ})) live &= ~2u;
        if ((live&4) && !part[2].append({c,X,Y,between(c,f),between(c,e),XY})) live &= ~4u;
        if ((live&8) && !part[3].append({X,Y,Z,XY,XZ,YZ})) live &= ~8u;
    }
    for (int i = 0; i < 4; ++i)
        if (live & (1u << i)) subdivide(part[i], depth+1);
}

void no_vector(const Rules& w) {
    for (Int s : {Int(-1),Int(1)}) for (Int t : {Int(-1),Int(1)}) {
        Active region;
        region.count = 0;
        bool live = true;
        for (auto p = w.rbegin(); p != w.rend(); ++p) {
            const Matrix& m = *p;
            auto upper = [](Range v, Int sign) { return sign == 1 ? v.high : -v.low; };
            live = region.append({m[0][0].high,m[1][1].high,m[2][2].high,
                                  upper(m[0][1],s),upper(m[0][2],t),upper(m[1][2],s*t)});
            if (!live) break;
        }
        if (live) subdivide(region, 0);
    }
}

// The following triangles concern only the fourth row. Preserve wire order
// and keep exact dyadic vertices so that inherited patches have no drift.
using Point = array<Int,3>;
using Tile = array<Point,3>;

Point midpoint(Point u, Point v) {
    for (int i = 0; i < 3; ++i) {
        verify((u[i]+v[i])%2 == 0, "tile precision");
        u[i] = (u[i]+v[i])/2;
    }
    return u;
}

array<Tile,4> split(const Tile& p) {
    Point a = midpoint(p[1],p[2]), b = midpoint(p[0],p[2]), c = midpoint(p[0],p[1]);
    return {Tile{p[0],c,b},Tile{c,p[1],a},Tile{b,a,p[2]},Tile{a,b,c}};
}

vector<Tile> initial_tiles() {
    vector<Tile> start;
    for (Int z : {base,-base}) for (Int y : {base,-base}) {
        Tile octant{Point{base,0,0}, Point{0,y,0}, Point{0,0,z}};
        for (const auto& s : split(octant))
            for (const auto& t : split(s)) start.push_back(t);
    }
    verify(start.size() == 64, "base tile count");
    return start;
}

struct FixedRow {
    array<Matrix,6> pairings;
    array<Range,6> lengths;
    Matrix gram;
    Int maximum;

    Range score(const Matrix& test) const {
        Range result;
        for (int i = 0; i < 6; ++i) {
            auto value = contraction(test, pairings[i])/lengths[i];
            result = i == 0 ? value : positive_union(result, value);
        }
        return result;
    }
};

struct Box {
    Matrix G;
    Range determinant;
    Int weight, fourth_minimum;
    Rules reference;
    array<Matrix,27> inverse;

    bool build(Range x, Range y, Range z) {
        if (Big(6000)*x.high <= Big(2003)*base || x.high < y.low ||
            y.high < z.low || y.high < -z.high) return false;
        G = Matrix{Vec{unit,-x,-y}, Vec{-x,unit,-z}, Vec{-y,-z,unit}};
        Range squares = squared(x)+squared(y)+squared(z);
        Range triple = x*y*z;
        // Keep both boundaries for the equality case.
        if (Big(9)*(squares+integer(3)*triple).high < Big(4)*base) return false;
        Range det = unit-squares-integer(2)*triple;
        if (Big(25)*det.high < Big(12)*base || Big(27)*det.low > Big(16)*base)
            return false;
        determinant = common(det, Range((integer(12)/integer(25)).low,
                                        (integer(16)/integer(27)).high));

        // Inverse coefficient enclosure by polarization on the box.
        // Each axis has endpoint pairs (lo,lo), (lo,hi), (hi,hi).
        struct Controls { Range first, second; };
        auto controls = [](Range t) {
            Range a(t.low), b(t.high);
            return array<Controls,3>{Controls{a,a*a},
                                     Controls{Range(base/2)*(a+b),a*b}, Controls{b,b*b}};
        };
        int id = 0;
        Range envelope;
        Int min_sum = cap;
        for (auto X : controls(x)) for (auto Y : controls(y)) for (auto Z : controls(z)) {
            Range xx = unit-X.second, yy = unit-Y.second, zz = unit-Z.second;
            Range yz = X.first+Y.first*Z.first;
            Range xz = Y.first+X.first*Z.first;
            Range xy = Z.first+X.first*Y.first;
            Range d = xx+yy+zz-integer(2)-integer(2)*X.first*Y.first*Z.first;
            verify(d.low > 0, "inverse coefficient denominator");
            envelope = id == 0 ? d : positive_union(envelope, d);
            Matrix m = {Vec{zz/d,yz/d,xz/d}, Vec{yz/d,yy/d,xy/d}, Vec{xz/d,xy/d,xx/d}};
            inverse[id++] = m;
            min_sum = min(min_sum, scalar(ones,apply_to(m,ones)).low);
        }
        if (envelope.high < determinant.low || determinant.high < envelope.low) return false;
        determinant = common(determinant, envelope);
        // Keep the independent determinant restriction in the score test.
        // The sum of the entries of adj(G) has this scalar expression.
        Range sum_adj = integer(3)-squares+integer(2)*(x+y+z+x*y+x*z+y*z);
        min_sum = max(min_sum,(sum_adj/determinant).low);
        Int root = radical((integer(3)/Range(determinant.high)).low).low;
        weight = min(3*base/4, 3*base-root);
        if (weight < base/2) return false;
        fourth_minimum = base+Int(floor_over(Big(max(Int(0),min_sum-3*base))*base, 3*weight));

        for (int i = 0; i < 3; ++i) {
            Matrix axis{};
            axis[i][i] = unit;
            reference.push_back(G-axis);
            int j = (i+1)%3, k = (i+2)%3;
            if (3*G[j][k].magnitude() < 2*base)
                reference.push_back(five_ninths*G-determinant*axis-
                                    G[j][k]*symmetric(G[j],G[k]));
        }
        return true;
    }

    bool fourth(const Tile& t, FixedRow& a) const {
        int n = 0;
        Vec v[3];
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) v[i][j] = Range(t[i][j]);
        for (int i = 0; i < 3; ++i) for (int j = i; j < 3; ++j) {
            Matrix polar = symmetric(v[i],v[j]);
            a.pairings[n] = polar;
            a.lengths[n] = contraction(G,polar);
            verify(a.lengths[n].low > 0, "normalization denominator");
            ++n;
        }
        Range f = a.score(symmetric(ones,ones));
        if (f.high < fourth_minimum || f.low > 9*base) return false;
        a.maximum = min(f.high,9*base);
        for (int i = 0; i < 3; ++i) for (int j = i; j < 3; ++j) {
            Int lo = cap, hi = -cap;
            for (int k = 0; k < 6; ++k) {
                Range q = a.pairings[k][i][j]/a.lengths[k];
                lo = min(lo,q.low);
                hi = max(hi,q.high);
            }
            lo = max(lo, i == j ? Int(0) : -base);
            hi = min(hi, base);
            if (lo > hi) return false;
            a.gram[i][j] = a.gram[j][i] = Range(lo,hi);
        }
        for (const Matrix& wall : reference) {
            bool possible = false;
            for (const Matrix& p : a.pairings)
                if (contraction(wall,p).high >= 0) { possible = true; break; }
            if (!possible) return false;
        }
        return true;
    }

    Rules constraints(const FixedRow& a) const {
        Rules tests = reference;
        tests.push_back(Range(a.maximum)*G-symmetric(ones,ones));
        for (int i = 0; i < 3; ++i) {
            const auto& A = a.gram;
            int j = (i+1)%3, k = (i+2)%3;
            Matrix cross{};
            cross[j][j] = A[k][k];
            cross[k][k] = A[j][j];
            cross[j][k] = cross[k][j] = -A[j][k];
            tests.push_back(G-cross);
            Vec factors = apply_to(A,G[i]), pairings = apply_to(G,factors);
            for (int l = 0; l < 3; ++l)
                pairings[l] = common(pairings[l], scalar(G[i],apply_to(A,G[l])));
            if (Big(9)*pairings[i].high < Big(4)*base) {
                tests.push_back(five_ninths*G-determinant*cross-
                                symmetric(G[i],pairings));
            }
        }
        return tests;
    }

    void separate(Rules& tests, const FixedRow* a, int tag) const {
        if (tag == 'E') {
            no_vector(tests);
            return;
        }
        verify(tag == 'C', "separator tag");
        Matrix L;
        for (int j = 0; j < 3; ++j) L[j][j] = Range(read_fixed(28));
        // The three stored off-diagonal entries multiply b_i b_j.
        for (int i = 0; i < 3; ++i) {
            int j = (i+1)%3, k = (i+2)%3;
            L[j][k] = L[k][j] = Range(read_fixed(28)/2);
        }
        Int threshold = read_fixed(26);
        array<Int,6> scores = {L[0][0].low,L[1][1].low,L[2][2].low,
                               threshold,threshold,threshold};
        if (a) scores[3] = a->score(L).high;

        // For any r, sum d_i s_i <= 3r + cap * sum (s_i-r)_+.
        // Taking the best r among the six scores avoids sorting or LP calls.
        Big limit = Big(4)*base*cap;
        for (Int r : scores) {
            Big z = Big(3)*base*r;
            for (Int s : scores) z += Big(weight)*max(Int(0),s-r);
            limit = min(limit,z);
        }
        for (const auto& M : inverse)
            verify(Big(base)*contraction(L,M).low > limit, "mass support");
        tests.push_back(L-Range(threshold)*G);
        no_vector(tests);
        tests.pop_back();
        ++forms;
    }

    void both(Rules& tests, const FixedRow& a) const {
        Vec l, u;
        for (auto& v : l) v = Range(read_fixed(26));
        for (auto& v : u) v = Range(read_fixed(26));
        Range s(read_fixed(26)), t(read_fixed(26));
        verify(min(s.low,t.low) >= 0, "threshold sign");

        // Use all six polarized ratios to bound the squared axial component.
        const auto ll = symmetric(l,l), uu = symmetric(u,u);
        Int axial = 0;
        for (int i = 0; i < 6; ++i) {
            Range numerator = contraction(ll,a.pairings[i])+contraction(uu,a.pairings[i]);
            axial = max(axial,(numerator/a.lengths[i]).high);
        }
        // Prove strict slack by a 2x2 positive definiteness test at each
        // inverse control, avoiding square roots of spectral discriminants.
        auto factor = integer(2)*(unit+radical(determinant.high));
        Int allowance = (squared(s+t)/factor).low-axial;
        verify(allowance > 0, "joint allowance");
        for (const auto& M : inverse) {
            Vec lstar = apply_to(M,l), ustar = apply_to(M,u);
            Int h = allowance-scalar(l,lstar).high;
            Int k = allowance-scalar(u,ustar).high;
            Int r = common(scalar(l,ustar),scalar(u,lstar)).magnitude();
            verify(h > 0 && k > 0 && Big(h)*k > Big(r)*r, "joint eigenvalue");
        }
        tests.push_back(squared(s)*G-ll);
        separate(tests,&a,token());
        tests.back() = squared(t)*G-uu;
        separate(tests,&a,token());
        tests.pop_back();
        ++joints;
    }
};

// Read a redundant proposal only after proving the whole domain empty.
void unused(int tag) {
    if (tag == 'C') {
        for (int i = 0; i < 7; ++i) (void)read_fixed(28);
    } else verify(tag == 'E', "redundant proposal grammar");
    ++redundant;
}

void tile_step(const Box* box, const Tile& tile, vector<Tile>& later, int level) {
    verify(level <= 30, "tile nesting");
    ++faces;
    int tag = token();
    switch (tag) {
        case 'R':
            later.push_back(tile);
            return;
        case 'S':
            for (auto& component : split(tile)) tile_step(box,component,later,level+1);
            return;
    }
    FixedRow a;
    if (!box || !box->fourth(tile,a)) {
        if (tag == 'X') return;
        if (tag == 'P') {
            for (int j = 0; j < 8; ++j) (void)read_fixed(26);
            unused(token());
            unused(token());
        } else unused(tag);
        return;
    }
    verify(tag != 'X', "fourth triangle remains feasible");
    auto tests = box->constraints(a);
    if (tag == 'P') box->both(tests,a);
    else box->separate(tests,&a,tag);
}

void visit(int i, int j, int k, int depth, const vector<Tile>& tiles, bool vacuous = false) {
    verify(depth <= 22, "box nesting");
    ++boxes;
    auto coordinates = [depth](int numerator) {
        Int step = base >> depth;
        return Range(Int(numerator)*step,Int(numerator+1)*step);
    };
    Box data;
    bool empty = vacuous || !data.build(coordinates(i),coordinates(j),coordinates(k));
    int tag = token();
    if (tag == 'N') {
        vector<Tile> rest;
        for (const auto& piece : tiles) tile_step(empty ? nullptr : &data,piece,rest,0);
        if (rest.empty()) return;
        for (int a : {0,1}) for (int b : {0,1}) for (int c : {0,1})
            visit(2*i+a,2*j+b,2*k+c,depth+1,rest,empty);
    } else if (tag == 'X') {
        verify(empty, "parameter box remains feasible");
    } else if (empty) {
        unused(tag);
    } else {
        data.separate(data.reference,nullptr,tag);
    }
}

int argument(const char* value) {
    int x = 0;
    const char* end = value+std::strlen(value);
    auto result = std::from_chars(value,end,x);
    verify(result.ec == std::errc{} && result.ptr == end && -24 <= x && x <= 24,
           "index encoding");
    return x;
}
} // namespace

int main(int argc, char** argv) {
    verify(argc == 5, "usage: second i j k path");
    int i = argument(argv[1]), j = argument(argv[2]), k = argument(argv[3]);
    verify(10 <= i && i <= 23 && 0 <= j && j <= i && -j-1 <= k && k <= j,
           "index domain");
    input = std::fopen(argv[4],"rb");
    verify(input != nullptr, "cannot open proposed tree");
    visit(i,j,k,5,initial_tiles());
    verify(std::fgetc(input) == EOF && std::feof(input) && !std::ferror(input),
           "trailing or unread data");
    verify(std::fclose(input) == 0, "closing file");
    std::printf("%d %d %d %zu %llu %llu %llu %llu %llu %llu %d\n",i,j,k,cursor,
                (unsigned long long)boxes,(unsigned long long)faces,
                (unsigned long long)forms,(unsigned long long)joints,
                (unsigned long long)refinements,(unsigned long long)redundant,deepest);
}
