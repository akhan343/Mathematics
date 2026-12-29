"""Search for binary certificates of both ordinary critical ranks at once.

Run at the project root. Python 3.10 or later suffices. This is an untrusted
search routine. The main Lean proof uses the direct certificates of
orders below 6000 and smaller tree proofs for the other orders.
The optional large direct certificates can also be checked individually.
"""
from argparse import ArgumentParser
from math import comb
from pathlib import Path
from random import Random

from binary_orbit import array, bits, column, index, matrix


def cases():
    pairs = [(p, n) for p, last in [(4, 26), (5, 20), (6, 18), (7, 17), (8, 17)]
             for n in range(max(9, 2*p), last+1)]
    return sorted(pairs, key=lambda pn: comb(pn[1], pn[0]))


def tangent(p, n):
    base = (1 << p)-1
    return (base,) + tuple((base ^ (1 << i)) | (1 << j)
                           for j in range(p, n) for i in reversed(range(p)))


def trial(p, n, profile, seed=0):
    T = tangent(p, n)
    d, M = len(T), comb(n, p)
    m, r = divmod(M, d)
    order = index(p, n)
    rng = Random(seed)
    piv = [0]*M
    out = []
    for i in range(m + bool(r)):
        need = d if i < m else r
        for attempt in range(40):
            weights = next(w for j, w in profile if attempt < j)
            g = matrix(T, n, rng, weights)
            new, kept, nz = [], [], 0
            for a in T:
                x = column(a, 0, g, order)
                nz += x.bit_count()
                while x and piv[x.bit_length()-1]:
                    x ^= piv[x.bit_length()-1]
                if not x:
                    if need == d:
                        break
                    continue
                y = x.bit_length()-1
                piv[y] = x
                new.append(y)
                kept.append(a)
                if len(new) == need:
                    break
            if len(new) == need:
                break
            for y in new:
                piv[y] = 0
        else:
            return None
        out.append((tuple(kept), g, nz))
    return out


def profiles(p, n):
    # The first component of each pair is the end of an interval of
    # attempts. The second is the multiset of support sizes to sample.
    if p >= 7:
        return [
            [(6, [1, 2, 2]), (12, [1, 2, 2, 2]), (20, [2]), (40, [2, 3])],
            [(4, [1, 2, 2, 2]), (12, [1, 2, 2, 3]), (20, [2]), (40, [2, 2, 3])],
            [(12, [1, 2, 2, 3]), (20, [2]), (40, [2, 2, 3])],
            [(12, [1, 2, 2, 2, 3]), (20, [2]), (40, [2, 2, 3])],
            [(40, [2, 2, 3])],
        ]
    if p >= 5:
        return [
            [(2, [1, 2, 2]), (8, [1, 2, 2, 3]), (20, [2, 2, 3]), (40, [2, 3])],
            [(8, [1, 2, 2, 2, 3]), (20, [2, 2, 3]), (40, [2, 3])],
            [(8, [2, 2, 2, 3]), (40, [2, 3])],
            [(8, [2, 2, 3]), (40, [2, 3])],
            [(40, [2, 3])],
        ]
    return [
        [(1, [1]), (6, [1, 2]), (12, [1, 2, 2]), (20, [2]), (30, [2, 2, 3]), (40, [2, 3])],
        [(5, [1, 2, 2]), (10, [2]), (20, [2, 2, 3]), (40, [2, 3])],
        [(8, [2, 2, 3]), (40, [2, 3])],
        [(40, [2, 3])],
        [(40, [3])],
    ][2 if n >= 18 else 0:]


def solve(p, n):
    for j, profile in enumerate(profiles(p, n)):
        result = trial(p, n, profile)
        if result is not None:
            print(p, n, comb(n, p), len(result), j, sum(t[2] for t in result), flush=True)
            return result
    raise ValueError(f'No binary specialization found for {(p, n)}')


def source(p, n, out):
    T = tangent(p, n)
    m, r = divmod(comb(n, p), len(T))
    X = out[-1][0] if r else ()
    gs = [sum(k.bit_length() << (24*(j.bit_length()-1)+8*i)
              for j, a in g.items() for i, k in enumerate(bits(a))) for _, g, _ in out]
    if not r:
        gs.append(0)

    def word(xs):
        return hex(sum(x << (n*i) for i, x in enumerate(xs)))

    lines = [f'''module
import TR31.DirectProof
import TR31.DirectEncoding
public import TR31.Propagation

/- Generated with code/direct_binary.py. -/
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false
namespace TR31.Direct.P{p}N{n}

private def T : List ℕ := {array(T)}
private def X : List ℕ := {array(X)}
private def g : ℕ → ℕ := directMaps% {array(gs)}
private def u : ℕ → ℕ := directInverse% {p} {n} {word(T)} {word(X)} {array(gs)}
''']
    start = 0
    names = []
    while start < m:
        end, cost = start+1, out[start][2]
        while end < m and end-start < 6 and cost + out[end][2] < 3000:
            cost += out[end][2]
            end += 1
        name = f's{len(names)}'
        lines.append(f'private theorem {name} : series u g {p} {n} T {start} {end-start} = true := by decide +kernel')
        names.append(name)
        start = end

    def combine(terms):
        if len(terms) == 1:
            return terms[0]
        h = len(terms)//2
        return f'(series_add {combine(terms[:h])} {combine(terms[h:])})'

    lines.append(f'''private theorem allRows : series u g {p} {n} T 0 {m} = true := {combine(names)}

public theorem valid : ∀ s, secantDim {p} {n} s = expectedDim {p} {n} s :=
  endpoints (by decide) (by decide) {m} T X u g
    (by decide +kernel) (by decide +kernel) (by decide +kernel) allRows (by decide +kernel)

#print axioms valid
end TR31.Direct.P{p}N{n}
''')
    return '\n'.join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        help='write all selected certificates as Lean files under this directory')
    parser.add_argument('--pair', type=int, nargs=2, action='append', help='regenerate only (p, n)')
    args = parser.parse_args()
    print('p n order frames profile support-count', flush=True)
    for p, n in args.pair or cases():
        payload = source(p, n, solve(p, n))
        if args.output is not None:
            path = args.output/f'P{p}N{n}.lean'
        elif comb(n, p) < 6000:
            path = Path(f'lean/TR31/Direct/P{p}N{n}.lean')
        else:
            path = Path(f'certificates/direct-binary/P{p}N{n}.txt')
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_text() != payload:
            path.write_text(payload)


if __name__ == '__main__':
    main()
