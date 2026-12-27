// Standalone certificate verifier. This translation unit uses no search code.
// The only numeric types for the inequalities are integers. Build in C++20.
// Q = 2^44. Intermediate products use signed 128-bit arithmetic. Each rational
// enclosure operation rounds the lower endpoint down and upper endpoint up.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <vector>
using std::array;
using std::max;
using std::min;
using std::vector;
using Z = int64_t;
using Wide = __int128_t;
constexpr int bits = 44;
constexpr Z Q = Z(1) << bits;
FILE *in;
long long position = 0, cells = 0, patches = 0, duals = 0, pairs = 0, visited = 0;
[[noreturn]] void reject(const char *why) {
  fprintf(stderr, "REJECT byte %lld: %s\n", position, why);
  exit(2);
}
void require(bool ok, const char *why) {
  if (!ok)
    reject(why);
}
int get() {
  int a = getc(in);
  require(a != EOF, "incomplete tree");
  ++position;
  return a;
}
Z number(int shift) {
  Z v = 0;
  for (int i = 0; i < 4; i++)
    v += Z(get()) << (8 * i);
  if (v >= Z(1) << 31)
    v -= Z(1) << 32;
  return v * (Z(1) << (bits - shift));
}
Z checked(Wide v) {
  constexpr Z limit = Z(1) << 59;
  require(v >= -limit && v <= limit, "fixed point range");
  return Z(v);
}
Z up(Wide v) { return checked(-((-v) >> bits)); }
Z down(Wide v) { return checked(v >> bits); }
Z lower_root(Z n) {
  require(n >= 0 && n <= (Z(1) << 59), "radicand");
  if (n == 0)
    return 0;
  Wide goal = Wide(n) * Q;
  Z x = Z(1) << ((std::bit_width(uint64_t(n)) + bits + 1) / 2);
  while (true) {
    Z y = (x + Z(goal / x)) / 2;
    if (y >= x)
      break;
    x = y;
  }
  require(Wide(x) * x <= goal && Wide(x + 1) * (x + 1) > goal, "integer sqrt");
  return x;
}
struct B {
  Z l, h;
  B() : l(0), h(0) {}
  explicit B(Z v) : l(checked(v)), h(v) {}
  B(Z a, Z b) : l(checked(a)), h(checked(b)) {}
  Z mag() const { return max(-l, h); }
  bool empty() const { return l > h; }
};
B rational(Z a, Z b) {
  require(a >= 0 && a <= 100 && b > 0 && b <= 100000, "rational data");
  return B(a * Q / b, (a * Q + b - 1) / b);
}
B operator-(B x) { return B(-x.h, -x.l); }
B operator+(B x, B y) { return B(x.l + y.l, x.h + y.h); }
B operator-(B x, B y) { return x + (-y); }
B operator*(B x, B y) {
  Wide a = Wide(x.l) * y.l, b = Wide(x.l) * y.h, c = Wide(x.h) * y.l, d = Wide(x.h) * y.h;
  return B(down(min(min(a, b), min(c, d))), up(max(max(a, b), max(c, d))));
}
B sq(B x) {
  Z l = max(Z(0), max(x.l, -x.h));
  return B(down(Wide(l) * l), up(Wide(x.mag()) * x.mag()));
}
B root(B x) { return B(lower_root(x.l), lower_root(x.h) + 1); }
B reciprocal(B y) {
  require(y.l > 0, "nonpositive denominator");
  Wide r = Wide(Q) * Q;
  return B(checked(r / y.h), checked((r + y.l - 1) / y.l));
}
B meet(B x, B y) { return B(max(x.l, y.l), min(x.h, y.h)); }
B hull(B x, B y) { return B(min(x.l, y.l), max(x.h, y.h)); }
const B one(Q), two(2 * Q), three(3 * Q), half(Q / 2), fournine = rational(4, 9);
using Vec = array<B, 3>;
using Mat = array<B, 6>; // sorted as 00,11,22,12,02,01
using Form = array<Z, 6>;
using Walls = vector<Mat>;
int ix(int i, int j) { return i == j ? i : 6 - i - j; }
Mat diag(B x, B y, B z) { return Mat{x, y, z, B(), B(), B()}; }
Mat operator+(Mat a, const Mat &b) {
  for (int i = 0; i < 6; i++)
    a[i] = a[i] + b[i];
  return a;
}
Mat operator*(B c, Mat m) {
  for (auto &x : m)
    x = c * x;
  return m;
}
Mat operator-(Mat a, const Mat &b) {
  for (int i = 0; i < 6; i++)
    a[i] = a[i] - b[i];
  return a;
}
B dot(const Vec &x, const Vec &y) { return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]; }
B dual(const Mat &c, const Mat &p) {
  B s;
  for (int i = 0; i < 6; i++)
    s = s + c[i] * p[i];
  return s;
}
B product(const Mat &a, const Mat &b) {
  return (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) +
         two * (a[3] * b[3] + a[4] * b[4] + a[5] * b[5]);
}
Vec row(const Mat &m, int i) { return {m[ix(i, 0)], m[ix(i, 1)], m[ix(i, 2)]}; }
B eval(const Vec &p, const Mat &m, const Vec &q) {
  Vec v{dot(row(m, 0), p), dot(row(m, 1), p), dot(row(m, 2), p)};
  return dot(v, q);
}
Mat outer(const Vec &x, const Vec &y) {
  Mat m{};
  for (int i = 0; i < 3; i++)
    for (int j = i; j < 3; j++)
      m[ix(i, j)] = half * (x[i] * y[j] + y[i] * x[j]);
  return m;
}
Mat square(const Vec &x) { return outer(x, x); }

// Quadratic Bernstein bounds on triangles. The six coefficients are
// upper bounds for the symmetric polar values at vertex pairs.
constexpr int maxWalls = 18;
struct Region {
  int count = 0;
  Form f[maxWalls];
  bool push(const Form &m) {
    bool negative = true, nonnegative = true;
    for (auto x : m) {
      negative &= x < 0;
      nonnegative &= x >= 0;
    }
    if (negative)
      return false;
    if (!nonnegative) {
      require(count < maxWalls, "wall count");
      f[count++] = m;
    }
    return true;
  }
};
constexpr int halves[4][3][2] = {{{0, 0}, {0, 1}, {0, 2}},
                                 {{0, 1}, {1, 1}, {1, 2}},
                                 {{0, 2}, {1, 2}, {2, 2}},
                                 {{1, 2}, {0, 2}, {0, 1}}};
template <int t> Form half_net(const Form &m) {
  Form a;
  for (int i = 0; i < 3; i++)
    for (int j = i; j < 3; j++) {
      auto p = halves[t][i], q = halves[t][j];
      Z z = m[ix(p[0], q[0])] + m[ix(p[0], q[1])] + m[ix(p[1], q[0])] + m[ix(p[1], q[1])];
      a[ix(i, j)] = (z + 3) >> 2;
    }
  return a;
}
void close_region(const Region &, int);
template <int j> void subregion(const Region &r, int d) {
  Region s;
  for (int i = 0; i < r.count; i++)
    if (!s.push(half_net<j>(r.f[i])))
      return;
  close_region(s, d + 1);
}
void close_region(const Region &r, int d) {
  ++visited;
  require(r.count > 0 && d < 26, "unexcluded direction");
  subregion<0>(r, d);
  subregion<1>(r, d);
  subregion<2>(r, d);
  subregion<3>(r, d);
}
void no_direction(const Walls &rules) {
  for (int j = 0; j < 4; j++) {
    int s[3] = {1, j & 1 ? -1 : 1, j & 2 ? -1 : 1};
    Region r;
    bool open = true;
    for (const auto &m : rules) {
      Form h{};
      for (int u = 0; u < 3; u++)
        for (int v = u; v < 3; v++) {
          int k = ix(u, v);
          h[k] = s[u] == s[v] ? m[k].h : -m[k].l;
        }
      if (!r.push(h)) {
        open = false;
        break;
      }
    }
    if (open)
      close_region(r, 0);
  }
}
struct Triangle {
  array<Vec, 3> v;
  int depth;
  Triangle at(int j) const {
    require(depth < 23, "triangle depth");
    Triangle t;
    t.depth = depth + 1;
    for (int i = 0; i < 3; i++)
      for (int k = 0; k < 3; k++) {
        Z a = v[halves[j][i][0]][k].l, b = v[halves[j][i][1]][k].l;
        require((a + b) % 2 == 0, "midpoint grid");
        t.v[i][k] = B((a + b) / 2);
      }
    return t;
  }
};
struct Patch {
  array<Mat, 6> polar, raw;
  array<B, 6> scale;
  Mat box;
  B top;
  B norm;
};
const Mat ones{one, one, one, one, one, one};
// A stricter interval test can make an encoded cut redundant. Consume
// the record when the domain is already proved empty. Such a leaf is
// counted only as a direct deletion, never as a verified dual inequality.
long long redundant = 0;
void discard(int r) {
  ++redundant;
  if (r == 'C')
    for (int i = 0; i < 28; i++)
      get();
  else
    require(r == 'E' || r == 'X', "redundant leaf encoding");
}
struct Domain {
  Mat G;
  B D, limit, score;
  Walls rules;
  array<Mat, 27> inverse;
  bool init(const Vec &v) {
    ++cells;
    auto [z, y, x] = v;
    if (x.h <= Q * 2003 / 6000 || x.h < y.l || y.h < z.l || y.h < -z.h)
      return false;
    B s = sq(x) + sq(y) + sq(z), p = x * y * z;
    D = meet(one - s - two * p, B(rational(12, 25).l, rational(16, 27).h));
    if (D.empty() || (s + three * p).h < fournine.l)
      return false;
    G = {one, one, one, -z, -y, -x};
    limit = meet(three - root(three * reciprocal(D)), B(Q / 2, 3 * Q / 4));
    require(!limit.empty(), "pivot capacity");
    Mat adj = {one - sq(z), one - sq(y), one - sq(x), z + x * y, y + x * z, x + y * z};
    B L = product(reciprocal(D) * adj, ones);
    B upper(limit.h);
    score = one + (L - three) * reciprocal(three * upper);
    // Degree (2,2,2) Bernstein representation of adj(G)/det(G).
    // Products in different coordinates are tensor products.
    int n = 0;
    auto coord = [](B v, int j) {
      return j == 0 ? B(v.l) : j == 2 ? B(v.h) : half * B(v.l + v.h);
    };
    auto second = [&](B v, int j) { return j == 1 ? B(v.l) * B(v.h) : sq(coord(v, j)); };
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++)
        for (int k = 0; k < 3; k++) {
          B a = coord(z, i), b = coord(y, j), c = coord(x, k);
          B u = second(z, i), w = second(y, j), t = second(x, k);
          B den = one - u - w - t - two * a * b * c;
          require(den.l > 0, "inverse control denominator");
          inverse[n++] =
              reciprocal(den) * Mat{one - u, one - w, one - t, a + b * c, b + a * c, c + a * b};
        }
    for (int i = 0; i < 3; i++) {
      Mat e{};
      e[i] = one;
      rules.push_back(G - e);
      if (3 * v[i].mag() < 2 * Q) {
        auto j = (i + 1) % 3, k = (i + 2) % 3;
        rules.push_back(rational(5, 9) * G - D * e + v[i] * outer(row(G, j), row(G, k)));
      }
    }
    return true;
  }
  // Compute rigorous enclosures for the additional row aa^T in the
  // coordinate system of the three reference rows.
  bool patch(const Triangle &t, Patch &a) const {
    array<Mat, 6> p;
    int n = 0;
    for (int i = 0; i < 3; i++)
      for (int j = i; j < 3; j++) {
        p[n] = outer(t.v[i], t.v[j]);
        B d = product(p[n], G);
        a.norm = n ? hull(a.norm, d) : d;
        a.raw[n] = p[n];
        a.scale[n] = reciprocal(d);
        a.polar[n] = a.scale[n] * p[n];
        B f = (product(p[n], ones) * a.scale[n]);
        a.top = n ? hull(a.top, f) : f;
        if (!n)
          a.box = a.polar[n];
        else
          for (int k = 0; k < 6; k++)
            a.box[k] = hull(a.box[k], a.polar[n][k]);
        ++n;
      }
    a.top = meet(a.top, B(0, 9 * Q));
    if (a.top.empty() || a.top.h < score.l)
      return false;
    for (int i = 0; i < 6; i++) {
      a.box[i] = meet(a.box[i], B(i < 3 ? 0 : -Q, Q));
      if (a.box[i].empty())
        return false;
    }
    for (const Mat &m : rules) {
      bool possible = false;
      for (const auto &x : p)
        if (product(m, x).h >= 0) {
          possible = true;
          break;
        }
      if (!possible)
        return false;
    }
    return true;
  }
  Walls restrict_to(const Patch &a) const {
    Walls w = rules;
    w.push_back(B(a.top.h) * G - ones);
    for (int i = 0; i < 3; i++) {
      int j = (i + 1) % 3, k = (i + 2) % 3;
      Mat e{};
      e[j] = a.box[k];
      e[k] = a.box[j];
      e[i + 3] = -a.box[i + 3];
      w.push_back(G - e);
      Vec r = row(G, i), v{};
      for (int l = 0; l < 3; l++)
        v[l] = meet(eval(r, a.box, row(G, l)), eval(row(G, l), a.box, r));
      if (v[i].h < fournine.l)
        w.push_back(rational(5, 9) * G - D * e - outer(r, v));
    }
    return w;
  }
  void linear(int code, const Patch *a, Walls w) const {
    if (code == 'E') {
      no_direction(w);
      return;
    }
    require(code == 'C', "bad separator code");
    ++duals;
    Mat c;
    for (auto &t : c)
      t = B(number(28));
    Z bound = number(26);
    Z lower = dual(c, inverse[0]).l;
    for (size_t i = 1; i < inverse.size(); i++)
      lower = min(lower, dual(c, inverse[i]).l);
    // Upper bound the support function over the six masses with known
    // sum and cap. The largest coefficients receive mass first.
    Form val{c[0].h, c[1].h, c[2].h, bound, bound, bound};
    if (a) {
      val[3] = (dual(c, a->raw[0]) * a->scale[0]).h;
      for (int j = 1; j < 6; j++)
        val[3] = max(val[3], (dual(c, a->raw[j]) * a->scale[j]).h);
    }
    std::sort(val.begin(), val.end(), std::greater<>());
    Z left = 3 * Q;
    Wide upper = 0;
    for (auto h : val) {
      Z d = min(limit.h, left);
      upper += Wide(d) * h;
      left -= d;
    }
    require(left == 0 && upper < Wide(lower) * Q, "weighted separation");
    for (int j = 3; j < 6; j++)
      c[j] = half * c[j];
    w.insert(w.begin(), c - B(bound) * G);
    no_direction(w);
  }
  void double_cut(const Triangle &t, const Patch &a, const Walls &w) const {
    ++pairs;
    Vec l, r;
    for (auto &u : l)
      u = B(number(26));
    for (auto &u : r)
      u = B(number(26));
    B s(number(26)), h(number(26));
    require(s.l >= 0 && h.l >= 0, "negative thresholds");
    Z R = 0, beta = 0;
    for (const auto &m : inverse) {
      B x = eval(l, m, l), y = eval(r, m, r), z = eval(l, m, r);
      B disc = sq(x - y) + B(4 * Q) * sq(z);
      R = max(R, (half * (x + y + root(disc))).h);
    }
    for (const auto &u : t.v)
      beta = max(beta, (sq(dot(l, u)) + sq(dot(r, u))).h);
    B rhs = (B(R) + B(beta) * reciprocal(a.norm)) * (two + two * root(D));
    require(sq(s + h).l > rhs.h, "joint bound");
    Walls u = w;
    u.push_back(sq(s) * G - square(l));
    linear(get(), &a, u);
    u.back() = sq(h) * G - square(r);
    linear(get(), &a, u);
  }
  void check_patch(const Triangle &t, vector<Triangle> &next, bool void_box) const {
    ++patches;
    int code = get();
    if (code == 'S') {
      for (int j = 0; j < 4; j++)
        check_patch(t.at(j), next, void_box);
      return;
    }
    if (code == 'R') {
      next.push_back(t);
      return;
    }
    Patch a;
    bool ok = !void_box && patch(t, a);
    if (code == 'X') {
      require(!ok, "patch deletion");
      return;
    }
    if (!ok) {
      if (code == 'P') {
        for (int i = 0; i < 32; i++)
          get();
        discard(get());
        discard(get());
      } else
        discard(code);
      return;
    }
    Walls u = restrict_to(a);
    if (code == 'P')
      double_cut(t, a, u);
    else
      linear(code, &a, u);
  }
};
void check_cell(const Vec &x, const vector<Triangle> &list, int level,
                bool empty_parent = false) {
  require(level <= 22, "box depth");
  Domain d;
  bool ok = !empty_parent && d.init(x);
  int code = get();
  if (code == 'X') {
    require(!ok, "box deletion");
    return;
  }

  if (code != 'N') {
    if (ok)
      d.linear(code, nullptr, d.rules);
    else
      discard(code);
    return;
  }
  vector<Triangle> next;
  for (const Triangle &t : list)
    d.check_patch(t, next, !ok);
  if (next.empty())
    return;
  for (int j = 0; j < 8; j++) {
    Vec y = x;
    for (int k = 0; k < 3; k++) {
      auto m = (x[k].l + x[k].h) / 2;
      if ((j >> k) & 1)
        y[k].l = m;
      else
        y[k].h = m;
    }
    check_cell(y, next, level + 1, !ok);
  }
}
int parse(const char *s) {
  int x;
  auto end = s + strlen(s);
  auto r = std::from_chars(s, end, x);
  require(r.ec == std::errc{} && r.ptr == end && -24 <= x && x <= 24, "box index");
  return x;
}
int main(int argc, char **argv) {
  require(argc == 5, "usage: check i j k certificate");
  int i = parse(argv[1]), j = parse(argv[2]), k = parse(argv[3]);
  require(10 <= i && i < 24 && 0 <= j && j <= i && -j - 1 <= k && k <= j, "box out of range");
  in = fopen(argv[4], "rb");
  require(in, "no proof file");
  vector<Triangle> list;
  for (int p = 0; p < 4; p++) {
    Triangle t{};
    for (int l = 0; l < 3; l++)
      t.v[l][l] = l > 0 && (p >> (l - 1) & 1) ? -one : one;
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++)
        list.push_back(t.at(a).at(b));
  }
  auto g = [](int t) { return B(t * (Q / 32), (t + 1) * (Q / 32)); };
  check_cell({g(k), g(j), g(i)}, list, 5);
  require(getc(in) == EOF && !ferror(in), "trailing data or read error");
  require(fclose(in) == 0, "file close");
  printf("%d %d %d %lld %lld %lld %lld %lld %lld %lld\n", i, j, k, position, cells, patches,
         duals, pairs, visited, redundant);
}
