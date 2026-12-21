// Exact upper bound for an affine quotient over F_1009, followed by candidate
// generation by scalar Krylov sequences. Run through joint_affine.py.
// The independent lower-bound check only needs check_joint_affine.py and
// the univariate representations. No Krylov identity is assumed there.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int p = 1009;
int inv[p];
int mod(int64_t a) {
  int b = a % p;
  return b < 0 ? b + p : b;
}
using V = vector<int>;
using R = vector<pair<int, int>>;
using T = vector<vector<R>>;
// Character labels in degree one and on the two current spanning lists.
// maps[i][l] gives multiplication by x_i from item l of pr into cu.
// x_0 denotes the homogenizer. All maps are also valid after x_0=1.
V vars, pr, cu;
T maps;
int n;

// Stream rows into an echelon basis over F_p. A dense copy is used
// when a row has more than 16 percent nonzero terms. At most 200000
// pivots and at most 8000 summands in any incoming product contribute
// to an entry. Even before normalization by at most p-1, the absolute
// value is bounded by (200000+2*8000)*(p-1)^2.
struct Mat {
  int m, rank = 0;
  vector<int64_t> acc;
  vector<R> rows;
  vector<V> dense;
  int first;
  Mat(int sz) : m(sz), acc(m), rows(m), dense(m), first(m) {
    assert(0 <= sz && sz <= 200000);
  }
  void term(int col, int64_t v) {
    assert(col >= 0 && col < m);
    first = min(first, col);
    acc[col] += v;
  }
  void push() {
    for (int i = first; i < m; i++) {
      int64_t q = mod(acc[i]);
      acc[i] = 0;
      if (!q)
        continue;
      if (dense[i].size()) {
        int const *ptr = dense[i].data();
        int64_t *tmp = acc.data() + i + 1;
        q = p - q;
        for (int t = 0; t < m - i - 1; t++)
          tmp[t] += q * ptr[t];
      } else if (rows[i].size()) {
        for (auto [c, a] : rows[i])
          if (c != i)
            acc[c] -= q * a;
      } else {
        rank++;
        R &r = rows[i];
        r.push_back({i, 1});
        q = inv[q];
        for (int c = i + 1; c < m; c++) {
          int a = mod(acc[c] * q);
          acc[c] = 0;
          if (a)
            r.push_back({c, a});
        }
        if (25 * r.size() > 4 * (m - i)) {
          dense[i].resize(m - i - 1);
          for (auto [c, a] : r)
            if (c != i)
              dense[i][c - i - 1] = a;
        }
        break;
      }
    }
    first = m;
  }
  // free basis global tags in nx
  vector<R> back(V &nx, int color) {
    int base = nx.size();
    vector<R> out(m);
    for (int i = 0; i < m; i++)
      if (rows[i].empty()) {
        out[i] = {{int(nx.size()), 1}};
        nx.push_back(color);
      }
    vector<int64_t> tmp(nx.size() - base);
    for (int i = m - 1; i >= 0; i--)
      if (rows[i].size()) {
        auto &res = out[i];
        for (auto [c, a] : rows[i])
          if (c != i)
            for (auto [k, b] : out[c])
              tmp[k - base] -= a * b;
        for (int k = base; k < nx.size(); k++) {
          int a = mod(tmp[k - base]);
          tmp[k - base] = 0;
          if (a)
            res.push_back({k, a});
        }
      }
    return out;
  }
};
R combo(R const &r, vector<R> const &col, vector<int64_t> &buf) {
  if (r.empty())
    return {};
  if (r.size() == 1 && r[0].second == 1)
    return col[r[0].first];
  int lo = buf.size(), hi = -1;
  for (auto [k, a] : r)
    for (auto [t, b] : col[k]) {
      buf[t] += a * b;
      lo = min(lo, t);
      hi = max(hi, t);
    }
  R out;
  for (int j = lo; j <= hi; j++) {
    int a = mod(buf[j]);
    buf[j] = 0;
    if (a)
      out.push_back({j, a});
  }
  return out;
}
struct Word {
  int i, j, l, sz;
};
// The next spanning list consists of all x_i times cu, modulo
// x_i*maps[j][l] - x_j*maps[i][l]. Every row vanishes identically
// in the affine quotient. Any missing relations only weaken the bound.
void step() {
  T nxt(n, vector<R>(cu.size()));
  // When a basis element k of cu is exactly z*l, the commutation
  // relation rewrites x_i*k as z*maps[i][l] for every i>0.
  // The omitted columns are reconstructed after elimination.
  V nx;
  V pre(cu.size(), -1);
  for (int l = 0; l < pr.size(); l++)
    if (maps[0][l].size() == 1 && maps[0][l][0].second == 1)
      pre[maps[0][l][0].first] = l;
  for (int color = 0; color < 32; color++) {
    vector<V> slot(n, V(cu.size(), -1));
    int sz = 0;
    for (int i = n - 1; i >= 0; i--)
      for (int k = 0; k < cu.size(); k++)
        if ((vars[i] ^ cu[k]) == color && (!i || pre[k] < 0))
          slot[i][k] = sz++;
    if (!sz)
      continue;
    Mat a(sz);
    vector<Word> words;
    for (int i = 1; i < n; i++)
      for (int j = 0; j < i; j++)
        for (int l = 0; l < pr.size(); l++) {
          if ((pr[l] ^ vars[i] ^ vars[j]) != color)
            continue;
          if (j == 0 && maps[0][l].size() == 1 && pre[maps[0][l][0].first] == l)
            continue;
          words.push_back(
              {i, j, l, int(maps[i][l].size() + maps[j][l].size())});
        }
    stable_sort(words.begin(), words.end(),
                [](Word a, Word b) { return a.sz < b.sz; });
    auto fill = [&](int i, R const &r, int s) {
      for (auto [k, b] : r) {
        if (i && pre[k] >= 0)
          for (auto [t, c] : maps[i][pre[k]])
            a.term(slot[0][t], s * b * c);
        else
          a.term(slot[i][k], s * b);
      }
    };
    for (auto w : words) {
      fill(w.i, maps[w.j][w.l], 1);
      fill(w.j, maps[w.i][w.l], -1);
      a.push();
    }
    auto tbl = a.back(nx, color);
    for (int i = 0; i < n; i++)
      for (int k = 0; k < cu.size(); k++)
        if (slot[i][k] >= 0)
          nxt[i][k] = std::move(tbl[slot[i][k]]);
  }
  assert(nx.size() <= 8000);
  vector<int64_t> buf(nx.size());
  for (int i = 1; i < n; i++)
    for (int k = 0; k < cu.size(); k++)
      if (pre[k] >= 0)
        nxt[i][k] = combo(maps[i][pre[k]], nxt[0], buf);
  pr = std::move(cu);
  cu = std::move(nx);
  maps = std::move(nxt);
}
// z-columns are independent singletons or combinations of these, hence every
// kernel generator gives extra relations by multiplying the generator by all
// variables.
bool sat() {
  V pre(cu.size(), -1);
  for (int l = 0; l < pr.size(); l++)
    if (maps[0][l].size() == 1 && maps[0][l][0].second == 1)
      pre[maps[0][l][0].first] = l;
  V dep;
  for (int l = 0; l < pr.size(); l++)
    if (maps[0][l].size() != 1 || pre[maps[0][l][0].first] != l)
      dep.push_back(l);
  if (dep.empty())
    return false;
  V nx;
  vector<R> tbl(cu.size());
  for (int c = 0; c < 32; c++) {
    V ids(cu.size(), -1);
    int sz = 0;
    // eliminate z slots last
    for (int b = 0; b <= 1; b++)
      for (int k = 0; k < cu.size(); k++)
        if (cu[k] == c && ((pre[k] >= 0) == b))
          ids[k] = sz++;
    Mat a(sz);
    for (int i = 1; i < n; i++)
      for (int l : dep)
        if ((vars[i] ^ pr[l]) == c) {
          for (auto [k, b] : maps[i][l])
            a.term(ids[k], b);
          for (auto [k, b] : maps[0][l]) {
            assert(pre[k] >= 0);
            for (auto [t, d] : maps[i][pre[k]])
              a.term(ids[t], -b * d);
          }
          a.push();
        }
    auto tmp = a.back(nx, c);
    for (int k = 0; k < cu.size(); k++)
      if (ids[k] >= 0)
        tbl[k] = std::move(tmp[ids[k]]);
  }
  if (nx.size() == cu.size())
    return false;
  cerr << " sat " << cu.size() << " -> " << nx.size() << " zker " << dep.size()
       << endl;
  assert(nx.size() <= 8000);
  vector<int64_t> buf(nx.size());
  for (auto &m : maps)
    for (auto &r : m)
      r = combo(r, tbl, buf);
  cu = std::move(nx);
  return true;
}
// Berlekamp-Massey is used solely to discover univariate factors.
V recurrence(V const &s) {
  int L = 0, m = 1, b = 1;
  V C(s.size() + 1), B(s.size() + 1);
  C[0] = B[0] = 1;
  for (int k = 0; k < s.size(); k++) {
    int64_t d = s[k];
    for (int j = 1; j <= L; j++)
      d += C[j] * s[k - j];
    int r = mod(d);
    if (!r) {
      m++;
      continue;
    }
    V old = C;
    int factor = mod(inv[b] * r);
    for (int j = 0; j <= k + 1 - m; j++)
      C[j + m] = mod(C[j + m] - factor * B[j]);
    if (2 * L <= k) {
      L = k + 1 - L;
      B = old;
      b = r;
      m = 1;
    } else
      m++;
  }
  C.resize(L + 1);
  reverse(C.begin(), C.end());
  return C;
}
int16_t center(int u) { return u > 504 ? u - p : u; }
void emit(V const &v) {
  for (int a : v)
    cout << a << " ";
  cout << "\n";
}
// The seed initializes xorshift32. A single linear form gives a scalar
// recurrence and coordinate numerators. The centered dot products fit
// in a signed 32-bit integer since 8000*504^2 < 2^31.
void recover(vector<R> const &one, unsigned seed) {
  int N = cu.size();
  assert(N < 8000);
  V id(N, -1);
  for (int i = 0; i < N; i++)
    id[maps[0][i][0].first] = i;
  uint32_t state = seed;
  auto randp = [&]() {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return int(state % p);
  };
  V lambda(n);
  for (int i = 1; i < n; i++)
    lambda[i] = randp();
  vector<int16_t> mat(N * N);
  for (int j = 0; j < N; j++) {
    V row(N);
    for (int i = 1; i < n; i++)
      for (auto [k, b] : maps[i][id[j]])
        row[k] += b * lambda[i];
    for (int t = 0; t < N; t++)
      mat[j * N + t] = center(mod(row[t]));
  }
  vector<V> seq(n);
  vector<int16_t> v(N), w(N);
  for (auto &t : v)
    t = center(randp());
  for (int t = 0; t < 2 * N; t++) {
    for (int i = 0; i < n; i++)
      if (!i || t < N) {
        int64_t q = 0;
        for (auto [k, a] : one[i])
          q += a * v[k];
        seq[i].push_back(mod(q));
      }
    for (int j = 0; j < N; j++) {
      int z = 0;
      auto row = mat.data() + j * N;
      for (int k = 0; k < N; k++)
        z += row[k] * v[k];
      w[j] = center(mod(z));
    }
    v.swap(w);
  }
  V pol = recurrence(seq[0]);
  cerr << "seed " << seed << " degree " << pol.size() - 1 << " of " << N
       << " cpu " << double(clock()) / CLOCKS_PER_SEC << endl;
  emit(lambda);
  emit(pol);
  for (auto const &s : seq) {
    V out(pol.size() - 1);
    for (int r = 0; r < out.size(); r++) {
      int64_t z = 0;
      for (int j = r + 1; j < pol.size(); j++)
        z += pol[j] * s[j - r - 1];
      out[r] = mod(z);
    }
    emit(out);
  }
}
int main(int argc, char **argv) {
  if (argc < 2)
    return 1;
  for (int i = 1; i < p; i++)
    for (int j = 1; j < p; j++)
      if ((i * j) % p == 1)
        inv[i] = j;
  int N;
  cin >> n >> N;
  assert(cin && n > 0 && n <= 21 && N > 0 && N <= 8000);
  vars.resize(n);
  cu.resize(N);
  for (auto &a : vars) {
    cin >> a;
    assert(cin && a >= 0 && a < 32);
  }
  assert(vars[0] == 0);
  pr = vars;
  for (auto &a : cu) {
    cin >> a;
    assert(cin && a >= 0 && a < 32);
  }
  maps.resize(n, vector<R>(n));
  for (auto &m : maps)
    for (auto &r : m) {
      int l;
      cin >> l;
      assert(cin && l >= 0 && l <= N);
      r.resize(l);
      for (auto &q : r) {
        cin >> q.first >> q.second;
        assert(cin && q.first >= 0 && q.first < N && q.second > 0 &&
               q.second < p);
      }
    }
  vector<R> one(n);
  for (int i = 0; i < n; i++)
    one[i] = {{i, 1}};
  for (int d = 2; d <= 12; d++) {
    while (sat()) {
    }
    vector<int64_t> buf(cu.size());
    for (auto &q : one)
      q = combo(q, maps[0], buf);
    V seen(cu.size());
    for (auto const &r : maps[0])
      if (r.size() == 1 && r[0].second == 1)
        seen[r[0].first] = 1;
    int rk = accumulate(seen.begin(), seen.end(), 0);
    cerr << "d " << d << " dim " << cu.size() << " z " << rk << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
    // The unit lies in the span at every stage. When all cu basis
    // vectors already appear as z*pr vectors, dehomogenization
    // makes the span of pr closed under multiplication by every
    // variable, so the full affine dimension is at most |cu|.
    if (pr.size() == cu.size() && rk == cu.size()) {
      cout << cu.size() << "\n";
      for (int k = 1; k < argc; k++)
        recover(one, atoi(argv[k]));
      return 0;
    }
    step();
  }
  return 1;
}
