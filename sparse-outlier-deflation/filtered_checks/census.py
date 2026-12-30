"""Enumerate all sign and retention masks at order four."""
from fractions import Fraction as Q
from itertools import product

from reference import add, eye, gram, inv, mul, omega, psd, scale, transpose


def orbit(k, orientation, j):
    # C = U diag(16,...,16, 1,...,1). Work in the left singular basis.
    # All powers are computed as scalar rational powers, independently
    # of the sparse vector recurrences in terminal.py.
    assert k in (1, 2)
    U = eye(4)
    if orientation == "spread":
        U = [[Q((-1)**((i & b).bit_count()), 2) for b in range(4)] for i in range(4)]
    assert gram(U, 4) == eye(4)
    sigma = [Q(16)]*k + [Q(1)]*(4-k)
    lam = [(s*s/16)**100 for s in sigma]
    p = Q(1, 4**j)
    G = [[z*(1+s*s) for z in row] for row, s in zip(eye(4), sigma, strict=True)]
    total = embed = comparable = weight = Q(0)
    paths = 0
    for signs in product("01", repeat=4):
        for keep in product((False, True), repeat=4):
            r = sum(keep)
            mass = p**r * (1-p)**(4-r) / 16
            if mass == 0:
                continue
            paths += 1
            words = ["0"*(2*j) if hit else "1"*(2*j) for hit in keep]
            W = omega(dict(shape=[4, 4], sign_bits=signs, words=words,
                           mode="normalized", depth=j))
            W = mul(transpose(U), W)
            Q0 = W[:k]
            frame_good = r > 0 and psd(add(mul(Q0, transpose(Q0)), eye(k), -Q(1, 2)))
            if r:
                F = [[x*v for x in row] for row, v in zip(W, lam, strict=True)]
                H = add(eye(r), gram(F, r))
                J = [[x*v for x in row] for row, v in zip(F, sigma, strict=True)]
                P = add(eye(4), mul(mul(J, inv(H)), transpose(J)))
            else:
                P = eye(4)
            good = psd(add(scale(33, P), G, -1))
            assert psd(add(G, P, -1)) and (not frame_good or good)
            total += mass
            embed += mass*frame_good
            comparable += mass*good
            weight += mass*r
    assert total == 1 and weight == 4*p
    return dict(k=k, orientation=orientation, rate=str(p), paths=paths,
                total=str(total), embedding=str(embed), gram_upper_33=str(comparable),
                expected_width=str(weight))


def report():
    return [orbit(k, s, j) for k in (1, 2) for s in ("coordinate", "spread") for j in (0, 1)]


if __name__ == "__main__":
    import json
    print(json.dumps(report(), indent=2))
