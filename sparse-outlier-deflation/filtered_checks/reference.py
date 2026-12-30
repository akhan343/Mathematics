"""Unmetered dense rational checks. These routines supply no solver input."""
from fractions import Fraction as Q


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def transpose(A):
    return [list(col) for col in zip(*A, strict=True)]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q(0))


def matvec(A, x):
    return [dot(row, x) for row in A]


def mul(A, B):
    T = transpose(B)
    return [[dot(x, y) for y in T] for x in A]


def scale(a, A):
    return [[a*x for x in row] for row in A]


def add(A, B, c=1):
    return [[x+c*y for x, y in zip(row, line, strict=True)]
            for row, line in zip(A, B, strict=True)]


def gram(A, d):
    return mul(transpose(A), A) if A else scale(0, eye(d))


def power(A, n):
    B = eye(len(A))
    while n:
        if n % 2:
            B = mul(B, A)
        n //= 2
        if n:
            A = mul(A, A)
    return B


def inv(A):
    """Gauss-Jordan with exact pivoting, independent of mixed-column updates."""
    n = len(A)
    B = [row[:] + e for row, e in zip(A, eye(n), strict=True)]
    for j in range(n):
        p = next(i for i in range(j, n) if B[i][j])
        B[p], B[j] = B[j], B[p]
        B[j] = [z/B[j][j] for z in B[j]]
        for i in range(n):
            if i != j:
                B[i] = [z-B[i][j]*y for z, y in zip(B[i], B[j], strict=True)]
    return [row[n:] for row in B]


def psd(A, strict=False):
    """Exact Schur complements. A zero pivot requires an entirely zero row."""
    assert transpose(A) == A
    B = [row[:] for row in A]
    while B:
        a = B[0][0]
        if a < 0 or (not a and (strict or any(B[0]))):
            return False
        if a:
            B = [[x-row[0]*c/a for x, c in zip(row[1:], B[0][1:], strict=True)]
                 for row in B[1:]]
        else:
            B = [row[1:] for row in B[1:]]
    return True


def sandwich(A, B):
    return psd(add(B, A, -Q(1, 2))) and psd(add(scale(Q(3, 2), A), B, -1))


def integer_upper(G, P):
    """Least positive integer b with G <= bP."""
    def ok(b):
        return psd(add(scale(b, P), G, -1))
    lo, hi = 0, 1
    while not ok(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        j = (lo+hi)//2
        if ok(j):
            hi = j
        else:
            lo = j
    return hi


def dense(case):
    m, d = case["shape"]
    M = [[Q(0)]*d for _ in range(m)]
    for i, j, c in case["coo"]:
        M[i][j] = Q(c)
    return M


def verify_sampling(case):
    """The supplied C is the leading m by d block of a square source."""
    A = [[Q(z) for z in row] for row in case["source"]]
    n, u, k = len(A), Q(case["shift"]), case["k"]
    assert all(len(row) == n for row in A) and psd(gram(A, n), strict=True)
    assert 0 < k < n
    m, d = case["shape"]
    B = A[:m]
    C = [row[:d] for row in B]
    assert C == dense(case) and d <= n and m <= n
    # Delete the k leading columns. The residual has squared norm <= u.
    E = [[Q(0)]*k + row[k:] for row in A]
    assert psd(add(scale(u, eye(n)), gram(E, n), -1))
    assert sandwich(add(gram(A, n), eye(n), u), add(gram(B, n), eye(n), u))
    assert sandwich(add(mul(B, transpose(B)), eye(m), u),
                    add(mul(C, transpose(C)), eye(m), u))
    return A


def omega(case):
    """Walsh entries from binary parity, independently of the butterfly recursion."""
    m = case["shape"][0]
    signs = case["sign_bits"]
    D = len(signs)
    idx = [i for i, word in enumerate(case["words"]) if set(word) <= {"0"}]
    r = case.get("width", len(idx))
    if len(idx) > r:
        idx = []
    s = Q(1)
    if case["mode"] == "normalized":
        s = Q(2)**(case["depth"]-(D.bit_length()-1)//2)
    return [[s*(-1)**((i & j).bit_count() + (signs[i] == "0")) for j in idx] +
            [Q(0)]*(r-len(idx)) for i in range(m)]


def direct(case, r):
    """Return dense moments, K, P and the true shifted Gram."""
    m, d = case["shape"]
    C, W, u = dense(case), omega(case), Q(case["shift"])
    T = scale(1/(16*u), mul(C, transpose(C)))
    F = mul(power(T, 10*case["L"]), W)
    M = gram(F, r)
    J = mul(transpose(C), F) if m else [[Q(0)]*r for _ in range(d)]
    N = gram(J, r)
    H = add(eye(r), M)
    K = add(scale(u, H), N)
    if r:
        P = add(scale(u, eye(d)), mul(mul(J, inv(H)), transpose(J)))
    else:
        P = scale(u, eye(d))
    G = add(gram(C, d), eye(d), u)
    assert psd(P, strict=True) and psd(K, strict=True)
    assert psd(add(G, P, -1))
    if m and r:
        assert psd(add(scale(2**(10*case["L"]), eye(m)), mul(W, transpose(W)), -1))
    return M, scale(1/(16*u), N), K, P, G


def reference_solve(case, shifted, b):
    C = dense(case)
    if shifted:
        d = case["shape"][1]
        C = add(gram(C, d), eye(d), Q(case["shift"]))
    return matvec(inv(C), b)
