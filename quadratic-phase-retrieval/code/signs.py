"""Rebuild and check the two real dimension-seven sign-equivariant examples.

All arithmetic is integer arithmetic, with pairs for Gaussian integers.
The algebraic proofs of retrieval for the two input models are in
FR11.FanReflect and FR11.FanPairSign. Here we check the finite matrices
by recovering every ordered coefficient on basis-vector pairs.

Run python3 code/signs.py to verify, or pass --write to regenerate.
"""
from argparse import ArgumentParser
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "certificates"
AXES = [[int(i == j) for j in range(7)] for i in range(7)]


def multiply(p, q):
    coeff = [[0, 0] for _ in range(len(p) + len(q) - 1)]
    for i, (a, b) in enumerate(p):
        for j, (c, d) in enumerate(q):
            coeff[i+j][0] += a*c-b*d
            coeff[i+j][1] += a*d+b*c
    return coeff


def unpack(coeff):
    return [a[k] for k in (0, 1) for a in coeff]


def reflection(x, y):
    def polynomial(u):
        return list(zip(u[1:4], u[4:7]))

    p = multiply(polynomial(x), polynomial(y))
    p[1][0] += x[0]*y[0]
    return unpack(p) + [x[0]*y[i]+y[0]*x[i] for i in range(1, 7)]


def pair_sign(x, y):
    def polynomial(u):
        return [u[2:4], u[:2], u[4:6], (0, 0), (u[6], 0)]

    p = multiply(polynomial(x), polynomial(y))
    assert p[7] == [0, 0] and p[8][1] == 0
    return [p[8][0]] + unpack(p[:7])


def data(k, method, signs):
    rx = [-1]*k + [1]*(7-k)
    coeffs = [[method(x, y) for y in AXES] for x in AXES]
    matrices = []
    for j, sign in enumerate(signs):
        mat = [[coeffs[s][t][j] for t in range(7)] for s in range(7)]
        assert any(any(row) for row in mat)
        for s in range(7):
            for t in range(7):
                assert mat[s][t] == mat[t][s]
                assert mat[s][t]*rx[s]*rx[t] == sign*mat[s][t]
        matrices.append(mat)
    assert all(len(x) == len(signs) for row in coeffs for x in row)
    assert max(abs(u) for mat in matrices for row in mat for u in row) == 1
    return {"A": matrices, "input_signs": rx, "output_signs": signs}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    for name, spec in (
        ("reflection", (1, reflection, [1]*10+[-1]*6)),
        ("pair_sign", (2, pair_sign, [1]+[(-1)**k for k in range(7)]*2)),
    ):
        result = data(*spec)
        path = ROOT / f"{name}.json"
        if options.write:
            path.write_text(json.dumps(result, separators=(",", ":"))+"\n")
        if json.loads(path.read_text()) != result:
            raise ValueError(f"coefficient mismatch in {path.name}")
        print(f"{path.name} passed {len(result['A'])} integer matrices, "
              "ordered products, symmetry, parity, maximum absolute entry 1")


if __name__ == "__main__":
    main()
