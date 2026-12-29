#!/usr/bin/env python3
"""Check repeated-row moves on actual pencil tangents over F_1009.

The full ambient matrix is a direct sum over the Q column indices since each
point has a coordinate column.  Compute each block rank independently by
sparse elimination, including all centre lines from the coefficient mode.
The lower bounds over the finite field are also lower bounds over Q.
"""
import json

PRIME = 1009


def rank(rows):
    echelon = {}
    for entries in rows:
        v = {i: c % PRIME for i, c in entries.items() if c % PRIME}
        while v:
            col = min(v)
            if col not in echelon:
                inv = pow(v[col], -1, PRIME)
                echelon[col] = {i: (c * inv) % PRIME for i, c in v.items()}
                break
            m = v[col]
            for i, c in echelon[col].items():
                z = (v.get(i, 0) - c * m) % PRIME
                if z:
                    v[i] = z
                elif i in v:
                    del v[i]
    return len(echelon)


def test(d, l, n):
    P, Q = l + 2, l + 3

    def row(s):
        return s // 2 if s < 2 * d else s - d

    def beta(s):
        return (1, s + 1)

    def dest(s):
        return 1 if s < 2 * d else 1 + s % (n - 1)

    def coeff(s, t):
        if s >= 2 * d:
            return {0: 1, dest(s): t}
        if s % 2:
            return {0: 1, dest(s): t * t}
        return {0: 1}

    def vector(aw, b, u):
        return {(i, u, a): w * z for i, w in aw.items() for a, z in enumerate(b)}

    def tangent_slice(s, t):
        # All labels can vary their column vector in every column.
        rows = [vector(coeff(j, t), beta(j), row(j)) for j in range(l)]
        if s < l:
            rows.extend(vector(coeff(s, t), beta(s), u) for u in range(P))
            rows.extend(vector(coeff(s, t), b, row(s)) for b in ((1, 0), (0, 1)))
            rows.extend(vector({i: 1}, beta(s), row(s)) for i in range(n))
        return rows

    def limits(s):
        out = []
        if s >= l:
            return out
        for j in range(d):
            if s >= 2 * d:
                b = beta(s)
            elif s // 2 == j:
                b = beta(s ^ 1)
            else:
                b = beta(2 * j + 1 - (s % 2))
            out.append(vector({dest(s): 1}, b, j))
        return out

    before = after = perturbed = 0
    for s in range(Q):
        source = tangent_slice(s, 0)
        r0 = rank(source)
        r1 = rank(source + limits(s))
        r2 = rank(tangent_slice(s, 7))
        if r1 - r0 != (d if s < l else 0) or r1 != r2:
            raise ArithmeticError((d, l, n, s, r0, r1, r2))
        before += r0
        after += r1
        perturbed += r2
    if before != l * (n + P + Q - 1 - d) or after != l * (n + P + Q - 1):
        raise ArithmeticError("incorrect aggregate rank")
    return dict(pairs=d, labels=l, format=[2, P, Q, n], prime=PRIME, rank_base=before,
                rank_with_limits=after, rank_at_7=perturbed, directions_moved=after - before)


if __name__ == "__main__":
    for args in [(1, 2, 2), (1, 8, 4), (3, 11, 5), (20, 40, 2), (20, 51, 7)]:
        print(json.dumps(test(*args), sort_keys=True))
