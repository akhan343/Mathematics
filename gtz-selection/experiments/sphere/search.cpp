// Floating point certificate generator for spherical GTZ in rank three.
// All emitted decisions must pass check.cpp independently. No floating point
// value is itself a certificate. Compile with C++20, no fast math.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <functional>
#include <utility>
#include <vector>
using namespace std;
constexpr double eps = 1e-8;
struct I {
  double a, b;
  I() = default;
  I(double x) : a(x), b(x) {}
  I(double l, double h) : a(l), b(h) {}
  double mid() const { return .5 * (a + b); }
  bool empty() const { return a > b + eps; }
  I operator-() const { return {-b, -a}; }
  double absmax() const { return max(abs(a), abs(b)); }
};
I operator+(I x, I y) { return {x.a + y.a, x.b + y.b}; }
I operator-(I x, I y) { return {x.a - y.b, x.b - y.a}; }
I operator*(I x, I y) {
  double a = x.a * y.a, b = x.a * y.b, c = x.b * y.a, d = x.b * y.b;
  return {min(min(a, b), min(c, d)), max(max(a, b), max(c, d))};
}
I isect(I x, I y) { return {max(x.a, y.a), min(x.b, y.b)}; }
I sq(I x) {
  double a = x.a * x.a, b = x.b * x.b;
  return {x.a <= 0 && x.b >= 0 ? 0 : min(a, b), max(a, b)};
}
I inv(I x) {
  assert(x.a > 0);
  return {1. / x.b, 1. / x.a};
}
I isqrt(I x) { return {sqrt(x.a), sqrt(x.b)}; }
I cut(I x, int f) { return f ? I(x.mid(), x.b) : I(x.a, x.mid()); }

using V = array<I, 3>;
using D = array<double, 3>;
using Sym = array<I, 6>; // 00 11 22 12 02 01
using C = array<double, 6>;
I dot(V x, V y) { return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]; }
I inner(Sym x, C y) {
  I r = 0;
  for (int i = 0; i < 6; i++)
    r = r + x[i] * y[i];
  return r;
}
V mul(Sym g, V x) {
  V y;
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, k = (i + 2) % 3;
    y[i] = g[i] * x[i] + g[3 + j] * x[k] + g[3 + k] * x[j];
  }
  return y;
}
V scale(V a, I b) {
  for (auto &v : a)
    v = v * b;
  return a;
}
Sym outer(V a) { return {sq(a[0]), sq(a[1]), sq(a[2]), a[1] * a[2], a[0] * a[2], a[0] * a[1]}; }
Sym scale(Sym a, I b) {
  for (auto &v : a)
    v = v * b;
  return a;
}

template <class T> using vec = array<T, 6>;
template <class T> vec<T> add(vec<T> a, const vec<T> &b) {
  for (int i = 0; i < 6; i++)
    a[i] = a[i] + b[i];
  return a;
}
template <class T> vec<T> sub(vec<T> a, const vec<T> &b) {
  for (int i = 0; i < 6; i++)
    a[i] = a[i] - b[i];
  return a;
}
C scale(C c, double m) {
  for (auto &v : c)
    v *= m;
  return c;
}
C mid(const Sym &s) {
  C r;
  for (int i = 0; i < 6; i++)
    r[i] = s[i].mid();
  return r;
}
C dual(C c) {
  for (int i = 3; i < 6; i++)
    c[i] *= 2;
  return c;
}
double inner(C x, C y) {
  double v = 0;
  for (int i = 0; i < 6; i++)
    v += x[i] * y[i];
  return v;
}
I contract(Sym g, C x) { return inner(g, dual(x)); }
C prod(D x, D y) {
  C b;
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, k = (i + 2) % 3;
    b[i] = x[i] * y[i];
    b[i + 3] = .5 * (x[j] * y[k] + x[k] * y[j]);
  }
  return b;
}
Sym prod(V x, V y) {
  Sym b;
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, k = (i + 2) % 3;
    b[i] = x[i] * y[i];
    b[i + 3] = .5 * (x[j] * y[k] + x[k] * y[j]);
  }
  return b;
}
V axis(int i) {
  V u{};
  u[i] = 1;
  return u;
}
D average(D a, D b) { return {.5 * (a[0] + b[0]), .5 * (a[1] + b[1]), .5 * (a[2] + b[2])}; }
I bil(const V &u, const Sym &o, const V &v) { return dot(u, mul(o, v)); }
struct Grid {
  D e[3];
  int depth;
  Grid son(int i) const {
    D a = average(e[1], e[2]), b = average(e[0], e[2]), c = average(e[0], e[1]);
    if (i == 0)
      return {{e[0], c, b}, depth + 1};
    if (i == 1)
      return {{c, e[1], a}, depth + 1};
    if (i == 2)
      return {{b, a, e[2]}, depth + 1};
    return {{a, b, c}, depth + 1};
  }
  C form(int i) const {
    return i < 3 ? prod(e[i], e[i]) : prod(e[(i - 2) % 3], e[(i - 1) % 3]);
  }
};
struct Piece {
  Grid grid;
  Sym o;
  I score;
  // degree 2 Bernstein coefficients of b_i b_j / b Gb
  array<C, 6> lo, hi;
};
struct Rule {
  Sym m;
  // want b^T m b >= 0
  bool allows(const array<C, 6> &L) const {
    for (auto &c : L)
      if (contract(m, c).b >= -eps)
        return true;
    return false;
  }
};
using Rules = vector<Rule>;
C bestdir(const Piece &v, const C &c) {
  C best{};
  double m = -1e100;
  for (int i = 0; i < 6; i++) {
    double f = inner(v.hi[i], c);
    const C &o = f >= 0 ? v.hi[i] : v.lo[i];
    if (f < 0)
      f = inner(o, c);
    if (f > m) {
      m = f;
      best = o;
    }
  }
  return best;
}
// Gram box, inverse controls and inequalities for the outside rows.
struct Base {
  array<C, 27> H;
  int hcount = 0;
  C extremal(C c) const {
    double f = -1e100;
    int k = 0;
    for (int i = 0; i < hcount; i++) {
      double g = inner(H[i], c);
      if (g > f)
        f = g, k = i;
    }
    return scale(H[k], 1 / cap);
  }
  V X;
  Sym g, h;
  V col[3];
  I d, flow;
  double cap;
  Sym lens;
  Rules rules;
  bool init(V xx) {
    X = xx;
    auto [z, y, x] = X;
    if (x.b < y.a || y.b < z.a || y.b < -z.b)
      return false;
    I S = sq(x) + sq(y) + sq(z), T = x * y * z;
    d = isect(1 - S - 2 * T, {.48, 16. / 27});
    if (d.empty() || (S + 3 * T).b < 4. / 9 - eps)
      return false;
    g = {1, 1, 1, -z, -y, -x};
    h = scale(Sym{1 - sq(z), 1 - sq(y), 1 - sq(x), z + x * y, y + x * z, x + y * z}, inv(d));
    cap = 3 - sqrt(3 / d.b);
    lens = Sym{1, 1, 1, 1, 1, 1};
    flow = (inner(h, C{1., 1., 1., 2., 2., 2.}) - 3 + cap * 3) * inv(I(3 * cap));
    hcount = 0;
    // control net for inverse
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++)
        for (int k = 0; k < 3; k++) {
          auto v = [](I x, int i) { return i == 0 ? x.a : i == 1 ? x.mid() : x.b; };
          auto w = [&](I x, int i) { return i == 1 ? x.a * x.b : v(x, i) * v(x, i); };
          double X = v(x, i), Y = v(y, j), Z = v(z, k), xx = w(x, i), yy = w(y, j),
                 zz = w(z, k);
          double F = 1 - xx - yy - zz - 2 * X * Y * Z;
          assert(F > 0);
          H[hcount++] =
              scale(C{1 - zz, 1 - yy, 1 - xx, Z + X * Y, Y + X * Z, X + Y * Z}, 1 / F);
        }
    rules.clear();
    for (int i = 0; i < 3; i++)
      col[i] = mul(g, axis(i));
    for (int i = 0; i < 3; i++) {
      int j = (i + 1) % 3, k = (i + 2) % 3;
      auto E = outer(axis(i));
      rules.push_back({sub(g, E)});
      if (X[i].absmax() < 2. / 3 - eps)
        rules.push_back(
            {add(sub(scale(g, 5. / 9), scale(E, d)), scale(prod(col[j], col[k]), X[i]))});
    }
    return true;
  }
  Rules more(const Piece &v) {
    Rules r;
    r.push_back({sub(scale(g, v.score.b), lens)});
    for (int i = 0; i < 3; i++) {
      int j = (i + 1) % 3, k = (i + 2) % 3;
      // (a_j b_k-a_k b_j)^2
      Sym m{};
      m[j] = v.o[k];
      m[k] = v.o[j];
      m[3 + i] = -v.o[3 + i];
      r.push_back({sub(g, m)});
      if (bil(col[i], v.o, col[i]).b < 4. / 9 - eps) {
        V t;
        for (int l = 0; l < 3; l++)
          t[l] = bil(col[i], v.o, col[l]);
        r.push_back({sub(sub(scale(g, 5. / 9), scale(m, d)), prod(col[i], t))});
      }
    }
    return r;
  }
  bool make(Grid q, Piece &u) {
    array<C, 6> b;
    for (int i = 0; i < 6; i++)
      b[i] = q.form(i);
    for (auto &r : rules)
      if (!r.allows(b))
        return false;
    u.grid = q;
    for (auto &t : u.o)
      t = {99, -99};
    u.score = {99, -99};
    for (int i = 0; i < 6; i++) {
      I n = contract(g, b[i]);
      if (n.a <= 0.001) {
        if (q.depth >= 2) {
          fprintf(stderr, "bad n %g\n", n.a);
          abort();
        }
        return true;
      }
      u.lo[i] = scale(b[i], 1 / n.b);
      u.hi[i] = scale(b[i], 1 / n.a);
      I s = contract(lens, b[i]) * inv(n);
      u.score = {min(u.score.a, s.a), max(u.score.b, s.b)};
      for (int j = 0; j < 6; j++) {
        double a = u.lo[i][j], w = u.hi[i][j];
        u.o[j].a = min(u.o[j].a, min(a, w));
        u.o[j].b = max(u.o[j].b, max(a, w));
      }
    }
    u.score = isect(u.score, {0, 9});
    for (int j = 0; j < 6; j++) {
      u.o[j] = isect(u.o[j], {j < 3 ? 0. : -1., 1});
      if (u.o[j].empty())
        return false;
    }
    return !u.score.empty();
  }
};
Base A;
long long calls = 0, scanned = 0, qp = 0, loops = 0, nodecount = 0;

long long checks = 0, passes = 0;
// Choose the largest plausible threshold for a trial separator, then
// look for a direction exceeding it by subdividing projective space.
struct Probe {
  const Piece *a;
  Rules r;
  int limit;
  array<C, 17> forms;
  int n;
  double tau;
  C c, y;
  long long count;
  Probe(const Piece *a_, int limit_) : a(a_), limit(limit_) {
    r = A.rules;
    if (a) {
      Rules more = A.more(*a);
      r.insert(r.end(), more.begin(), more.end());
    }
  }
  bool cutoff(C w) {
    double m = 0;
    for (auto t : w)
      m = max(m, abs(t));
    if (m < 1e-15)
      return false;
    c = scale(w, 1 / m);
    for (auto &j : c)
      j = ldexp(round(ldexp(j, 28)), -28);
    int k = a ? 4 : 3;
    double cost[4] = {c[0], c[1], c[2], a ? inner(bestdir(*a, c), c) : 0.};
    sort(cost, cost + k, greater<>());
    double u = 3 / A.cap, b = inner(c, A.extremal(scale(c, -1.)));
    double lo = u - (6 - k);
    tau = 10.;
    for (int j = 0; j <= k; j++) {
      double p = max(lo, min(u, double(j)));
      double q = 0;
      for (int l = 0; l < k; l++)
        q += cost[l] * clamp(p - l, 0., 1.);
      if (p >= u - 1e-13) {
        if (b <= q + eps)
          return false;
      } else
        tau = min(tau, (b - q - eps) / (u - p));
    }
    tau = ldexp(floor(ldexp(tau, 26)), -26);
    if (tau < -15.)
      return false;
    return true;
  }
  bool split(Grid q) {
    checks++;
    count++;
    C h[6];
    double score[6];
    int mx = 0;
    for (int i = 0; i < 6; i++) {
      h[i] = q.form(i);
      score[i] = inner(forms[0], h[i]);
      if (score[i] > score[mx])
        mx = i;
    }
    if (score[mx] < 0)
      return false;
    int ic = mx < 3 ? mx : (mx + 1) % 3;
    bool good = score[ic] > 0;
    for (int j = 1; j < n; j++) {
      if (inner(forms[j], h[ic]) >= 0)
        continue;
      good = false;
      bool ok = false;
      for (int i = 0; i < 6; i++)
        if (i != ic && inner(forms[j], h[i]) >= 0) {
          ok = true;
          break;
        }
      if (!ok)
        return false;
    }
    if (good || q.depth >= limit || count > 8000) {
      int i = good ? ic : mx;
      I e = contract(A.g, h[i]);
      double s = inner(c, h[i]) > 0 ? e.a : e.b;
      y = scale(h[i], 1 / s);
      return true;
    }
    int first = mx < 3 ? mx : 3;
    if (split(q.son(first)))
      return true;
    for (int i = 0; i < 4; i++)
      if (i != first && split(q.son(i)))
        return true;
    return false;
  }
  bool test() {
    count = 0;
    n = r.size() + 1;
    Sym sep = scale(A.g, -tau);
    for (int j = 0; j < 6; j++)
      sep[j] = sep[j] + c[j] * (j < 3 ? 1. : .5);
    for (int j = 0; j < 4; j++) {
      Grid q = {{D{1, 0, 0}, D{0, j & 1 ? -1. : 1., 0}, D{0, 0, j & 2 ? -1. : 1.}}, 0};
      for (int i = 0; i < n; i++) {
        auto &m = i == 0 ? sep : r[i - 1].m;
        for (int k = 0; k < 3; k++) {
          forms[i][k] = m[k].b + eps;
          forms[i][k + 3] =
              (q.e[(k + 1) % 3][(k + 1) % 3] * q.e[(k + 2) % 3][(k + 2) % 3] > 0 ? eps : -eps) +
              2 * ((q.e[(k + 1) % 3][(k + 1) % 3] * q.e[(k + 2) % 3][(k + 2) % 3] > 0)
                       ? m[k + 3].b
                       : m[k + 3].a);
        }
      }
      if (split(q))
        return true;
    }
    return false;
  }
};

FILE *stream;
long long bytes = 0;
void emit(int x) {
  if (fputc(x, stream) == EOF)
    abort();
  bytes++;
}
void fixed(double t, int digits) {
  auto j = llround(ldexp(t, digits));
  if (j < INT32_MIN || j > INT32_MAX)
    abort();
  unsigned u = unsigned(j);
  for (int i = 0; i < 4; i++)
    emit((u >> (8 * i)) & 255);
}
struct Witness {
  C c;
  double t;
  void print() const {
    if (t < -100) {
      emit('E');
      return;
    }
    emit('C');
    for (double x : c)
      fixed(x, 28);
    fixed(t, 26);
  }
};
Witness cuts[2];
// Minimum-norm point iteration on the differences between inverse controls
// and achievable moments. We first allow only a finite direction list. When
// separation works, Probe may find another direction to append to the list.
// An inconclusive iteration leads to subdivision or a joint test.
struct Candidates {
  vector<C> v;
  const Piece *a;
  Probe probe;
  C warm{};
  Candidates(const Piece *aa, int d) : a(aa), probe(aa, d) {}
  C oracle(const C &c) const {
    loops++;
    scanned += v.size();
    double best = -1e100;
    C bestc{};
    for (auto &y : v) {
      double f = inner(y, c);
      if (f > best)
        best = f, bestc = y;
    }
    C b = a ? bestdir(*a, c) : bestc;
    array<pair<double, int>, 6> m;
    for (int i = 0; i < 3; i++)
      m[i] = {c[i], i};
    m[3] = a ? pair{inner(b, c), 3} : pair{best, 4};
    m[4] = m[5] = {best, 4};
    sort(m.begin(), m.end());
    C z = A.extremal(scale(c, -1.));
    for (int j = 0; j < 6; j++) {
      double u = min(1., max(0., 3. / A.cap - (5 - j)));
      if (!u)
        continue;
      int i = m[j].second;
      if (i < 3)
        z[i] -= u;
      if (i == 3)
        z = sub(z, scale(b, u));
      if (i == 4) {
        z = sub(z, scale(bestc, u));
      }
    }
    return z;
  }

  bool possible() {
    C c = dual(sub(scale(mid(A.h), 1. / A.cap), {.8, .8, .8, 0, 0, 0}));
    int m = 0;
    C P[9];
    double w[9]{};
    for (int j = 0; j < 124; j++) {
      auto h = oracle(c);
      if (inner(c, h) > 1e-12 || v.empty()) {
        qp++;
        if (!probe.cutoff(c)) {
          if (v.empty()) {
            probe.c = c;
            probe.tau = -1e6;
          } else
            break;
        }
        if (!probe.test()) {
          warm = probe.c;
          passes++;
          return false;
        }
        v.push_back(probe.y);
        h = oracle(c);
        if (inner(c, h) > 1e-10 && v.size() > 1)
          break;
      }
      P[m] = h;
      w[m++] = (j ? 0. : 1.);
      if (m > 7)
        break;
      bool bad = false;
      for (int k = 0; k <= 7; k++) {
        if (m == 1) {
          w[0] = 1.;
          break;
        }
        double mat[8][9]{};
        for (int i = 0; i < m; i++) {
          for (int l = 0; l < m; l++)
            mat[i][l] = inner(P[i], P[l]);
          mat[i][m] = mat[m][i] = 1;
        }
        mat[m][m + 1] = 1;
        for (int i = 0; i <= m; i++) {
          int p = i;
          for (int l = i + 1; l <= m; l++)
            if (abs(mat[l][i]) > abs(mat[p][i]))
              p = l;
          if (abs(mat[p][i]) < 1e-13) {
            bad = true;
            break;
          }
          if (p != i)
            swap(mat[p], mat[i]);
          for (int l = i + 1; l <= m; l++) {
            double f = mat[l][i] / mat[i][i];
            for (int b = i + 1; b <= m + 1; b++)
              mat[l][b] -= mat[i][b] * f;
          }
        }
        if (bad)
          break;
        double z[8]{};
        for (int i = m; i >= 0; i--) {
          double a = mat[i][m + 1];
          for (int l = i + 1; l <= m; l++)
            a -= mat[i][l] * z[l];
          z[i] = a / mat[i][i];
        }
        double f = 1;
        int q = -1;
        for (int i = 0; i < m; i++) {
          if (z[i] >= -1e-10)
            continue;
          double p = w[i] / (w[i] - z[i]);
          if (p < f)
            f = p, q = i;
        }
        for (int i = 0; i < m; i++)
          w[i] += f * (z[i] - w[i]);
        if (q < 0)
          break;
        --m;
        P[q] = P[m];
        w[q] = w[m];
      }
      if (bad)
        break;
      c = {};
      for (int i = 0; i < m; i++)
        c = add(c, scale(P[i], w[i]));
      if (inner(c, c) < 1e-17) {
        c = warm;
        break;
      }
      warm = c;
    }

    return true;
  }
};

V vminus(V a, V b) {
  for (int i = 0; i < 3; i++)
    a[i] = a[i] - b[i];
  return a;
}
V normalize(V x) { return scale(x, isqrt(inv(dot(x, mul(A.g, x))))); }
V project(V x, V a) { return vminus(x, scale(a, dot(x, mul(A.g, a)))); }
// Try two tests near an orthonormal pair in the fourth row's complement.
// Emit only if each branch succeeds. The constants here are heuristic.
bool paircut(const Piece &a, int lim) {
  auto q = a.grid;
  V b;
  for (int i = 0; i < 3; i++)
    b[i] = I((q.e[0][i] + q.e[1][i] + q.e[2][i]) / 3);
  for (int k = 0; k < 3; k++)
    if (b[k].a < .08)
      return false;
  b = normalize(b);
  for (auto &t : b)
    t = t.mid();
  V x = normalize(project(axis(0), b));
  for (auto &t : x)
    t = t.mid();
  V y = normalize(project(project(axis(1), b), x));
  for (auto &t : y)
    t = t.mid();
  V u = mul(A.g, x), v = mul(A.g, y);
  for (int j = 0; j < 3; j++) {
    u[j] = u[j].mid();
    v[j] = v[j].mid();
  }
  auto check = [&](V l, double c) {
    Candidates w(&a, lim);
    w.probe.r.push_back({sub(scale(A.g, c * c), outer(l))});
    if (w.possible())
      return false;
    cuts[0] = {w.probe.c, w.probe.tau};
    return true;
  };
  for (double angle : {50.}) {
    double c = cos(angle * .01745329252), d = sin(angle * .01745329252);
    V l = vminus(scale(u, c), scale(v, -d)), m = vminus(scale(u, d), scale(v, c));
    double R = 0, beta = 0;
    for (int i = 0; i < A.hcount; i++) {
      auto h = A.H[i];
      Sym t;
      for (int j = 0; j < 6; j++)
        t[j] = h[j];
      double a0 = bil(l, t, l).b, a1 = bil(m, t, m).b, a2 = bil(l, t, m).absmax();
      R = max(R, (a0 + a1 + sqrt((a0 - a1) * (a0 - a1) + 4 * a2 * a2)) * .5);
    }
    for (int i = 0; i < 3; i++) {
      V w;
      for (int j = 0; j < 3; j++)
        w[j] = q.e[i][j];
      beta = max(beta, (sq(dot(l, w)) + sq(dot(m, w))).b);
    }
    double mn = 1;
    for (int i = 0; i < 6; i++)
      mn = min(mn, contract(A.g, q.form(i)).a);
    double tau = sqrt((R + beta / mn) * (2 + 2 * sqrt(A.d.b))) + .00001;
    if (tau >= 1.965)
      continue;
    for (double z : {.023, 0.}) {
      double s = tau * .5 + z, t = tau * .5 - z;
      if (!check(l, s))
        continue;
      cuts[1] = cuts[0];
      if (!check(m, t))
        continue;
      emit('P');
      for (auto &v : l)
        fixed(v.mid(), 26);
      for (auto &v : m)
        fixed(v.mid(), 26);
      fixed(s, 26);
      fixed(t, 26);
      cuts[1].print();
      cuts[0].print();
      return true;
    }
  }
  return false;
}

long long per[40], total[40], done = 0, miss = 0;
int maxdep;
void report() {
  printf("pass %lld miss %lld CPU %.2fs, calls %lld checks %lld, lp %lld, dual %lld\n", done,
         miss, double(clock()) / CLOCKS_PER_SEC, calls, checks, qp, passes);
  for (int d = 5; d <= maxdep; d++)
    if (total[d])
      printf("%d:%lld/%lld ", d, per[d], total[d]);
  puts("");
  fflush(stdout);
}
// S subdivides the fourth-direction patch. R sends it to all Gram children.
void stage(vector<Grid> &out, const Grid &q, int depth, int lim) {
  Piece a;
  if (!A.make(q, a) || a.score.b < A.flow.a - eps) {
    emit('X');
    return;
  }
  calls++;
  Candidates c(&a, min(lim, a.grid.depth + 3));
  if (!c.possible()) {
    Witness{c.probe.c, c.probe.tau}.print();
    return;
  }
  if (a.grid.depth >= 8 && A.X[0].b < .17 && A.X[0].a > -.1 && A.X[1].b > .21 &&
      a.o[0].a < .7 && paircut(a, lim))
    return;
  if (a.grid.depth >= depth) {
    emit('R');
    out.push_back(q);
    return;
  }
  emit('S');
  for (int i = 0; i < 4; i++)
    stage(out, q.son(i), depth, lim);
}
// X deletes an empty box. N visits its current list of fourth-row patches.
void cell(V box, int d, const vector<Grid> &gr) {
  if (box[2].b <= 1. / 3 + .0005 || !A.init(box)) {
    emit('X');
    return;
  }
  total[d]++;
  vector<Grid> pending;
  int lim = d + 2;
  if (d == 5 || gr.size() > 5) {
    Candidates c(nullptr, lim);
    if (!c.possible()) {
      Witness{c.probe.c, c.probe.tau}.print();
      done++;
      return;
    }
  }
  emit('N');
  for (auto &q : gr)
    stage(pending, q, d, lim);
  if (pending.empty()) {
    done++;
    return;
  }
  per[d]++;
  if (d >= maxdep) {
    fprintf(stderr, "Unresolved at depth %d %.12g %.12g %.12g\n", d, box[2].mid(), box[1].mid(),
            box[0].mid());
    for (auto &q : pending)
      fprintf(stderr, " q %g %g %g\n", q.e[0][0], q.e[0][1], q.e[0][2]);
    exit(2);
  }
  for (int i = 0; i < 8; i++)
    cell({cut(box[0], i & 1), cut(box[1], i & 2), cut(box[2], i & 4)}, d + 1, pending);
}
int main(int argc, char **argv) {
  if (argc != 5) {
    fprintf(stderr, "usage: search i j k output\n");
    return 1;
  }
  maxdep = 19;
  int i = atoi(argv[1]), j = atoi(argv[2]), k = atoi(argv[3]);
  stream = fopen(argv[4], "wb");
  if (!stream)
    return 1;
  auto p = [](int i) { return I(i / 32., (i + 1) / 32.); };
  vector<Grid> gr;
  for (int i = 0; i < 4; i++) {
    Grid q = {{D{1, 0, 0}, D{0, i & 1 ? -1. : 1., 0}, D{0, 0, i & 2 ? -1. : 1.}}, 0};
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < 4; k++)
        gr.push_back(q.son(j).son(k));
  }
  cell({p(k), p(j), p(i)}, 5, gr);
  if (fclose(stream) != 0)
    return 1;
  printf("%d %d %d bytes %lld ", i, j, k, bytes);
  report();
}
