"""Rational Chebyshev refinement on a noncommuting filtered preconditioner."""
from fractions import Fraction as Q
from fixtures import make
from terminal import Terminal
from reference import add, direct, dot, eye, inv, matvec, mul, psd, scale, verify_sampling


def kernel(t, Kinv, b, lo, hi, degree):
    """RefineKernel.lean evaluated with the implicit filter and sparse Gram."""
    a = t.a

    def w0():
        return a.div(a.sub(a.add(hi, lo), a.mul(2, a.zero)), a.sub(hi, lo))

    v = t.apply(Kinv, b)
    x = [a.zero]*t.d
    t0 = a.div(2, a.sub(hi, lo))
    y = [a.mul(t0, z) for z in v]
    d, e = a.one, w0()
    for _ in range(degree):
        gy = a.axpy(t.u, y, t.C(t.C(y), True))
        r = t.apply(Kinv, gy)
        c = a.mul(2, w0())
        u = a.div(4, a.sub(hi, lo))
        ue = a.mul(u, e)
        z = [a.sub(a.add(a.sub(a.mul(c, yi), a.mul(u, ri)), a.mul(ue, vi)), xi)
             for xi, yi, ri, vi in zip(x, y, r, v, strict=True)]
        x, y = y, z
        d, e = e, a.sub(a.mul(c, e), d)
    reciprocal = a.div(a.one, d)
    return [a.mul(reciprocal, xi) for xi in x]


def dense_error(P, G, b, lo, hi, degree):
    """Compute T_degree(w(P inverse G)) x_* and its scalar normalization."""
    x = matvec(inv(G), b)
    w0 = (lo+hi)/(hi-lo)
    W = add(scale(w0, eye(len(x))), mul(inv(P), G), -2/(hi-lo))
    prev, cur = x, matvec(W, x)
    a, c = Q(1), w0
    for _ in range(degree):
        prev, cur = cur, [2*q-z for q, z in zip(matvec(W, cur), prev, strict=True)]
        a, c = c, 2*w0*c-a
    err = [z/a for z in prev]
    energy = dot(err, matvec(G, err))/dot(x, matvec(G, x))
    return [q-z for q, z in zip(x, err, strict=True)], energy, 1/a**2


def report():
    case = make("chebyshev", [[4, "1/4"], [0, "1/2"]], 1, mode="normalized",
                words=["00", "11", "01", "11"])
    verify_sampling(case)
    t = Terminal(case)
    b = list(map(Q, case["rhs"]))
    _, _, K, P, G = direct(case, t.r)
    Kinv = t.a.inverse(t.basis_core())
    assert Kinv == inv(K)
    assert mul(G, P) != mul(P, G)
    lo, hi = Q(1), Q(4)
    assert psd(add(G, P, -lo)) and psd(add(scale(hi, P), G, -1))
    # One C costs 6 operations, one transform 16, one T costs 16.
    apply = 2*(16 + 100*16) + 2*6 + 2 + 4 + 1
    gram = 2*6 + 2*t.d
    rows = []
    for degree in (0, 1, 2, 4, 8):
        t.a.clear()
        x = kernel(t, Kinv, b, lo, hi, degree)
        x0, E, bound = dense_error(P, G, b, lo, hi, degree)
        assert x0 == x and E <= bound
        count = sum(t.a.counts.values())
        assert count == apply + 2*t.d + 8 + degree*(apply + gram + 6*t.d + 11)
        rows.append(dict(degree=degree, slots=count, counts=t.a.counts.copy(),
                         relative_energy_squared=f"{float(E):.10g}", upper_squared=str(bound)))
    return dict(case=case, interval=[1, 4], tests=rows)


if __name__ == "__main__":
    import json
    print(json.dumps(report(), indent=2))
