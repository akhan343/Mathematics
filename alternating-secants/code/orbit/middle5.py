"""Two-cut trees and binary certificates for degree five in dimensions 21 through 81.

Run from the repository root via python3 code/orbit/middle5.py. All
geometric implications, column groups and rank tests are checked in Lean.
The generator is used only to find their data. The --emit option skips
the heuristic search and reconstructs proofs from the saved JSON trees.
In particular it is independent of the iteration order of integer sets
used to sample candidate cuts during the original CPython 3.15.2 search.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import json
import sys
from forest import key, complement, opening, emit_module
from route import preferred, sides, children
from shapes import classify, deficiency, divide, dual, sizes, tangent, weight

sys.path.insert(0, 'code')
import binary_orbit

DEST = Path('certificates/middle5')
OUT = Path('lean/TR31/MiddleFive')


def cases():
    for n in range(21, 82):
        M, d = comb(n, 5), 5*(n-5)+1
        for s in sorted({M//d, (M+d-1)//d}):
            yield n, s


def cut(S, u, L=None):
    a, b, t, s, c, f, H = S
    if L is None:
        L = [a+b-1]*len(H)
    v, w = children(S, sides(S, L), *u)
    assert weight(v)+weight(w)+f == weight(S)
    assert weight(v) <= comb(a+b-1, a) and weight(w) <= comb(a+b-1, a-1), (S[:6], u)
    return v, w


@lru_cache(None)
def fits(a, b, g):
    return set(g).issubset(tangent(a, b)) or set(dual(a+b, g)).issubset(tangent(b, a))


@lru_cache(300000)
def stop(S):
    """Stationarity, optionally after promotion to ordinary tangent spaces."""
    a, b, t, s, c, f, E = S
    M = comb(a+b, a)
    if weight(S) > M:
        raise ValueError(S)
    active = [(w, k) for w, k in sizes(S) if k]
    D = max((w for w, k in active), default=1)
    # Free lines only impose the total dimension constraint, already tested.
    bad = []
    for d, k in active:
        w = sum(e*j for e, j in active if e >= d)
        if w > d and w+(d-1)*(D-1) > M:
            bad.append(d)
    if not bad:
        return 'bc'
    if a > b or a < 3 or a+b < 10 or a > 5:
        return
    k = min(bad)-1
    count = sum(j for e, j in active if e > k)
    if count*(a*b+1) <= M and all(len(g) <= k or fits(a, b, g) for g, j in E if j):
        return ['pro', k]


@lru_cache(100000)
def worked(K):
    try:
        binary_orbit.solve(*K)
        return True
    except ValueError:
        return False


def price(S):
    """Number of columns requiring a binary witness, excluding free lines."""
    return weight(S)-S[5]


def numeric(S, limit=600):
    a, b = S[:2]
    return a+b <= 26 and price(S) <= limit and worked(key(S))


@lru_cache(5000)
def favor(a, b, g):
    """Split inherited masks toward ordinary stars, faces and tangent subsets."""
    def score(j):
        x, y = divide(g, j)
        bad = 0
        for d, e, u in ((a, b-1, x), (a-1, b, y)):
            if u and classify(d, e, u) < 0 and not fits(d, e, u):
                bad += len(u)
        return bad, max(len(x), len(y)), j

    return min(score(j) for j in range(a+b))[-1]


def axes(S):
    a, b, t, s, c, f, H = S
    outside = (a+b-1,)*len(H)
    # A second pivot on the outermost axis avoids a nonstandard tangent.
    if S[:6] == (4, 38, 509, 25, 4353, 422):
        yield outside
    if a >= 4 and H:
        yield tuple(favor(a, b, g) for g, k in H)
    yield outside
    if H:
        for K in [tuple(preferred(a, b, g) for g, k in H), (0,)*len(H)]:
            if K != outside:
                yield K


def intervals(S, L):
    """Require R−K ≤ D*i + b*j − x + a*l + y ≤ R on this cut."""
    a, b, t, s, c, f, H = S
    M = comb(a+b, a)
    R = comb(a+b-1, a-1) - a*t - s - weight(sides(S, L)[1])
    D = (a-1)*(b-1)
    K = M-weight(S)+f
    return R, D, K


def run3(S, depth=6):
    """Create a degree-two child of small groups and independent lines."""
    if r := stop(S):
        return r
    a, b, t, s, c, f, H = S
    if not depth or b < 3:
        return
    for L in axes(S):
        R, D, K = intervals(S, L)
        if R < 0:
            continue
        for j in range(min(s, 1)+1):
            low = R-b*j
            for l in [min(c, low//3)-r for r in range(6)]:
                if l < 0:
                    continue
                yl, yu = max(0, low-K-3*l), min((c-l)//2, low-3*l)
                if yl > yu:
                    continue
                for y in dict.fromkeys([yl, min(yu, max(yl, 4-s+j)), yu]):
                    u = 0, j, l, 0, y
                    X, Y = cut(S, u, L)
                    r = stop(Y)
                    if not r:
                        continue
                    if tr := run3(X, depth-1):
                        return [L, u, tr, r]
                    break
                else:
                    continue
                break


def ks(n):
    return list(dict.fromkeys([0, n, n//2, n//4, 3*n//4, n//10, 9*n//10, n//3, 2*n//3]))


def propose(S, L):
    """Determine the integral interval for y−x, then sample its endpoints."""
    a, b, t, s, c, f, H = S
    R, D, K = intervals(S, L)
    if R < 0:
        return
    used = set()
    for J in ks(s):
        for Z in ks(c):
            for ratio in [0, 1, 2]:
                dx, dy = J*ratio//4, (c-Z)*(2-ratio)//4
                for remain in {0, K//3, K}:
                    tgt = R-b*J+dx-a*Z-dy-remain
                    i = min(t, max(0, (tgt+D//2)//D))
                    res = R-D*i
                    j1 = min(s, max(0, (res+dx-a*Z-dy-remain+b//2)//b))
                    l1 = min(c, max(0, (res+dx-b*J-dy-remain+a//2)//a))
                    for j, l in ((J, Z), (j1, Z), (J, l1)):
                        need = res-b*j-a*l
                        xmax, ymax = j//2, (c-l)//2
                        low, hi = max(-xmax, need-K), min(ymax, need)
                        if low > hi:
                            continue
                        delta = max(low, min(hi, dy-dx))
                        for e in set([delta, low, hi]):
                            xl, yl = max(0, -e), max(0, e)
                            u = min(xmax-xl, ymax-yl)
                            for h in [0, u]:
                                tpl = i, j, l, xl+h, yl+h
                                if tpl not in used:
                                    used.add(tpl)
                                    yield tpl


def candidates(S, L):
    """Give preference to a stationary lower-degree child."""
    a = S[0]
    base, out = sides(S, L), []
    for u in propose(S, L):
        X, Y = children(S, base, *u)
        okX, okY = stop(X), stop(Y)
        if okX and okY:
            return [((0,), u, X, Y)]
        cost = int(not okY)*2+int(not okX)
        if a == 5:
            score = (cost, deficiency(X) if not okX else 0, deficiency(Y), u[1], -X[3])
        else:
            score = (cost, u[1] if not okY else 0, deficiency(Y) if not okY else 0,
                     u[4], deficiency(X), -X[3])
        out.append((score, u, X, Y))
    return sorted(out)


def tree(S):
    if r := stop(S):
        return r
    a, b = S[:2]
    if a > b:
        return ['dual', tree(complement(S))]
    if a == 3:
        if r := run3(S):
            return r
        return 'num' if numeric(S, 1350) else 'fail'
    if a < 3 or price(S) <= 300:
        if numeric(S, 1350):
            return 'num'
        if a < 3:
            return 'fail'
    for L in axes(S):
        rows = candidates(S, L)
        if rows:
            for _, u, X, Y in rows[:15]:
                r = tree(Y)
                if r != 'fail':
                    break
            return [L, u, tree(X), r]
    return 'num' if numeric(S, 1600) else 'fail'


def stats5(S, T, c, leaves, failed):
    if isinstance(T, str):
        c[T] += 1
        if T == 'fail':
            failed.add(S)
        if T == 'num':
            leaves.add(key(S))
        return
    if T[0] == 'dual':
        stats5(complement(S), T[1], c, leaves, failed)
        return
    if T[0] == 'pro':
        c['pro'+str(S[0])] += 1
        return
    c['cut'] += 1
    L, u, R, Q = T
    X, Y = cut(S, u, L)
    stats5(X, R, c, leaves, failed)
    stats5(Y, Q, c, leaves, failed)


def plan(n, s):
    p = 5
    M, d = comb(n, p), p*(n-p)+1
    L, rho = d-n, M-s*d
    r = s*(d-p)-comb(n-1, p)
    delta = min(range(min(0, rho), max(0, rho)+1),
                key=lambda z: (((r+z) % L) % 4, (r+z) % L, z))
    # Use the alternate allowable slack to avoid a dense residual.
    if (n, s) == (26, 620):
        delta = 26
    _, _, _, U, V = opening(p, n, s, delta)
    assert ((r+delta) % L) % 4 == 0
    return delta, tree(U), tree(V)


def save(path, text):
    """Leave unchanged files alone so a concurrent proof build can continue."""
    if not path.is_file() or path.read_text() != text:
        path.write_text(text)


def filename(n, s):
    return DEST / f'5_{n}_{s}.json'


def discover():
    DEST.mkdir(exist_ok=True)
    for n, s in cases():
        data = plan(n, s)
        path = filename(n, s)
        save(path, json.dumps(data, separators=(',', ':')) + '\n')
        print(path,flush=True)


def load():
    rows = []
    leaves = set()
    stats = Counter()
    for n, s in cases():
        data = json.loads(filename(n, s).read_text())
        d, x, y = data
        A, B, C, L, R = opening(5, n, s, d)
        bad = set()
        stats5(L, x, stats, leaves, bad)
        stats5(R, y, stats, leaves, bad)
        if bad:
            raise RuntimeError((n, s, [z[:6] for z in bad]))
        rows.append((5, n, s, data))
    print(len(rows), 'roots,', len(leaves), 'distinct binary leaves,', stats, flush=True)
    return rows, sorted(leaves)


def emit(rows, leaves):
    OUT.mkdir(exist_ok=True)
    ref = {}
    for start in range(0, len(leaves), 10):
        name = f'Block{start:03d}'
        text = binary_orbit.HEADER
        for q in range(start, min(len(leaves), start+10)):
            a, n, groups = leaves[q]
            profile, mat, nz = binary_orbit.solve(a, n, groups)
            ref[leaves[q]] = (f'TR31.Binary.Middle{q:04d}', f'TR31.MiddleFive.{name}')
            text += binary_orbit.theorem(q, a, n, groups, mat).replace('Leaf', 'Middle')
            print('leaf', q, a, n, len(groups), sum(map(len, groups)), profile, nz, flush=True)
        save(OUT / f'{name}.lean', text + 'end TR31.Binary\n')
    params = set()
    modules = []
    for start in range(0, len(rows), 5):
        name = f'Rows{start:03d}'
        modules.append(f'TR31.MiddleFive.{name}')
        params.update(emit_module(OUT / (name+'.lean'), rows[start:start+5], ref.__getitem__,
                                  'MiddleFive'))
    join(modules, params)


def join(modules, params):
    text = 'module\n' + ''.join('public import '+m+'\n' for m in modules)
    text += '''
/- Generated by code/orbit/middle5.py. Each row uses only smaller
ambient dimensions at its promoted leaves. -/
@[expose] public section
namespace TR31.MiddleFive
open Forest Forest.MiddleFive
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000

private theorem row {N a b : ℕ} (h₁ : Goal 5 N a) (h₂ : Goal 5 N b)
    (h : a = Layered.fast N 5 / (5*(N-5)+1) ∧
      b = (Layered.fast N 5 + 5*(N-5)) / (5*(N-5)+1)) :
    Goal 5 N (criticalLow 5 N) ∧ Goal 5 N (criticalHigh 5 N) := by
  rw [Layered.fast_eq] at h
  rw [h.1] at h₁
  rw [h.2] at h₂
  exact ⟨h₁,h₂⟩

private theorem endpoints (r : Rules) (e : Extra Node.promoteCheck)
    (N : ℕ) (hl : 21 ≤ N) (hu : N ≤ 81) (pr : Prior 5 N) :
    Goal 5 N (criticalLow 5 N) ∧ Goal 5 N (criticalHigh 5 N) := by
  interval_cases N
'''
    for n in range(21, 82):
        M, d = comb(n, 5), 5*(n-5)+1
        def goal(s):
            args = ' r e pr' if (5,n,s) in params else ' r'
            return f'(r_5_{n}_{s}{args})'
        text += f'  · exact row {goal(M//d)} {goal((M+d-1)//d)} (by decide +kernel)\n'
    text += '''
theorem all (rules : Rules) (e : Extra Node.promoteCheck)
    (base : Prior 5 21) (low : Prior 4 81)
    (N s : ℕ) (hl : 21 ≤ N) (hu : N ≤ 81) :
    secantDim 5 N s = expectedDim 5 N s := by
  induction N using Nat.strong_induction_on generalizing s with
  | ind N ih =>
    have pr : Prior 5 N := by
      intro a n ha ha' hn hn' hn'' k
      by_cases h : a = 5
      · subst a
        by_cases h₀ : 21 ≤ n
        · exact ih n hn'' k h₀ (by omega)
        exact base 5 n ha ha' hn hn' (by omega) k
      exact low a n ha (by omega) hn hn' (by omega) k
    obtain ⟨lo,hi⟩ := endpoints rules e N hl hu pr
    let m := N.choose 5
    let d := 5*(N-5)+1
    have hd : 0 < d := by unfold d; omega
    let b := (m+5*(N-5))/d
    have hb : m+5*(N-5) < (b+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    rw [add_mul,one_mul] at hb
    have hh : m ≤ b*d := by unfold d at *; omega
    rw [secantDim_eq_secRank]
    apply congrArg (fun k : ℕ => (k : WithBot ℕ∞))
    apply of_critical 5 N (by omega) (by omega)
    · exact (min_eq_right (Nat.div_mul_le_self m d)).ge.trans lo
    · exact (min_eq_left hh).ge.trans hi

#print axioms all
end TR31.MiddleFive
'''
    save(OUT.parent / 'MiddleFive.lean', text)


if __name__ == '__main__':
    if '--emit' not in sys.argv:
        discover()
    emit(*load())
