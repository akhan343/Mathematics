"""Exact budget checks for the terminal constructions of flat_all.tex.

These test the row counts, nonnegative coefficients, two-variable splits
and combined diagonal energies. They do not exhaust possible bases.
"""

from fractions import Fraction as F
from math import ceil, floor


def reciprocal(q, prec, eps, seed, sz):
    # first choose t*=1/q, then perturb by a bounded integer row mismatch
    e = len(eps)
    r = sz
    n = q * sz + prec
    la = [F(a, b) + F(c, n) for a, b, c in eps]
    theta = (F(r) - sum(la)) / (n - e)
    s = [(1 - v) / theta for v in la]
    l = [ceil((1 - F(a, b)) * q) - 1 for a, b, c in eps]
    tau = [v - t for v, t in zip(s, l)]
    assert all(0 < x < 2 for x in tau)
    k = seed
    M = sz * 100 // 101 // (2 * k) * (2 * k)
    N = r + k - M - e
    p = F(k, M)
    w = p + q * theta - 1
    assert 0 < w < 2 * theta
    w0 = w / theta
    b0 = q - 1 / theta
    D = N * b0 + M * w0
    H = D - sum(tau)
    assert H > 0 and H.denominator == 1 and D == q * k + (r - e) * b0
    targets = [F(1)] * int(H) + tau
    lengths = [floor(N * t / D) for t in targets]
    for i in range(N - sum(lengths)):
        lengths[i] += 1
    assert min(lengths) > 0 and sum(lengths) == N
    quotas = [(t - j * b0) / w0 for t, j in zip(targets, lengths)]
    assert sum(quotas) == M and min(quotas) > 2
    carry = 0
    count = 0
    for chain, (length, req, tgt) in enumerate(
        zip(lengths, quotas, targets, strict=True)
    ):
        before = carry
        rem = req - carry
        whole = 2 * int(rem / 2)
        tail = rem - whole
        carry = 2 - tail if tail else 0
        low = whole // length
        high = whole - low * length
        chips = [F(low + 1 if i < high else low) for i in range(length)]
        chips[0] += before
        chips[-1] += tail
        assert sum(chips) == req
        R = F(0)
        for j, m in enumerate(chips):
            t = (1 - m * w) / theta
            rr = R + (q - t)
            if j + 1 < length:
                assert 0 < rr < 1
                assert R + q - 2 + (2 - rr) == t
                count += q
            else:
                assert rr == tgt
                if chain < int(H):
                    assert tgt == 1 and R + q - 1 == t
                    count += q - 1
                else:
                    assert 0 < tgt < 2 and R + q - 2 + (2 - tgt) == t
                    assert tgt + l[chain - int(H)] == s[chain - int(H)]
                    count += q
            R = rr
    assert carry == 0
    count += sum(l)
    assert count + e + q * M == n
    return len(targets), min(lengths)


def low(r, n, la, k=5):
    e = len(la)
    theta = (r - sum(la)) / (n - e)
    d = 2 * ceil(1 / (2 * theta))
    assert d * theta >= 1 and d % 2 == 0
    M = r * 10 // 11 // (2 * k) * (2 * k)
    N = r + k - M - e
    w = F(k, M) + d * theta - 1
    s = [(1 - l) / theta for l in la]
    y = [(1 - (M // N + (i < M % N)) * w) / theta for i in range(N)]
    assert min(y) >= 8
    cnt = 0
    for j, x in enumerate(s):
        a = floor(x)
        b = x - a
        cnt += a
        if b:
            y[j] -= 2 - b
            cnt += 2
    for i in range(N - 1):
        t = y[i]
        assert t >= 5
        f = t - floor(t)
        cnt += floor(t) - 3 + 4
        y[i + 1] -= 1 - f
    assert y[-1].denominator == 1 and y[-1] >= 0
    cnt += int(y[-1])
    assert cnt + e + d * M == n


for q in range(2, 8):
    for prec in [-5, 0, 9]:
        for eps in [[], [(1, q, 1), (1, 2, -2), (5, 7, 0)], [(1, q, -1)]]:
            reciprocal(q, prec, eps, 29, 800000)
for r in [900, 1998, 10000]:
    for n in [r * 200 + 1, r * 500 - 7]:
        low(r, n, [F(2, 3), F(4, 7), F(99, 100)])
print("passed 54 reciprocal and 6 low-aspect exact budget assemblies")
