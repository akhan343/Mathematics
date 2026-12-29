#!/usr/bin/env python3
"""Integer realization and independent verifier of RA17.Diagonal.

Run with Python 3.10 or newer, using only the standard library.

    python3 code/interpolation.py generate 6 1 > /tmp/diagonal-6-1.json
    python3 code/interpolation.py verify /tmp/diagonal-6-1.json
    python3 code/interpolation.py test

Each measurement is a dense d by d matrix in row-major order. The output
count is d² − (d − 2r)². This is an upper bound and can exceed the optimum.
The kernel basis is indexed by the free coordinates of the top left square.
"""

import argparse
import json
import math
from pathlib import Path


def require(condition: bool, message: str) -> None:
    """Keep certificate checks active when Python runs with -O."""
    if not condition:
        raise ValueError(message)


def dimensions(d: int, r: int) -> int:
    require(type(d) is int and type(r) is int, "d and r must be integers")
    require(d >= 2 and 1 <= r and 2 * r <= d, "expected d ≥ 2 and 1 ≤ r ≤ d/2")
    return d - 2 * r


def extrapolation_weight(length: int, node: int, target: int) -> int:
    """Lagrange basis evaluation on nodes 0, ..., length-1, at target ≥ length."""
    return (
        (-1) ** (length - 1 - node)
        * math.comb(target, node)
        * math.comb(target - node - 1, length - node - 1)
    )


def generate(d: int, r: int) -> dict:
    c = dimensions(d, r)

    def blank() -> list[list[int]]:
        return [[0] * d for _ in range(d)]

    kernel = [blank() for _ in range(c * c)]
    for i in range(c):
        for j in range(c):
            kernel[c * i + j][i][j] = 1

    measurements = []
    for i in range(d):
        for j in range(d):
            if i < c and j < c:
                continue
            measurement = blank()
            measurement[i][j] = 1
            shift = j - i
            length = max(c - abs(shift), 0)
            for u in range(length):
                weight = extrapolation_weight(length, u, min(i, j))
                a, b = u + max(-shift, 0), u + max(shift, 0)
                measurement[a][b] = -weight
                kernel[c * a + b][i][j] = weight
            measurements.append(measurement)

    return {
        "d": d,
        "r": r,
        "m": d * d - c * c,
        "kernel_dimension": c * c,
        "measurements": measurements,
        "kernel_basis": kernel,
    }


def verify(data: dict) -> None:
    """Verify an integer file by finite differences, without generating weights.

    The vanishing of every length-th forward difference says a diagonal is
    polynomial of degree less than length. The corner is the identity basis,
    so all such interpolations occur independently. The tests give the identity
    on the remaining positions and vanish on the kernel basis. This recognizes
    the family of RA17.Diagonal.collect_ker up to measurement permutation.
    """
    require(type(data) is dict, "expected a JSON object")
    d, r = data["d"], data["r"]
    c = dimensions(d, r)
    m = d * d - c * c
    require(type(data["m"]) is int and data["m"] == m, "wrong count")
    require(
        type(data["kernel_dimension"]) is int and data["kernel_dimension"] == c * c,
        "wrong kernel dimension",
    )
    kernel, measurements = data["kernel_basis"], data["measurements"]
    for family, count in ((kernel, c * c), (measurements, m)):
        require(type(family) is list and len(family) == count, "wrong list length")
        for matrix in family:
            require(type(matrix) is list and len(matrix) == d, "wrong row count")
            for row in matrix:
                require(type(row) is list and len(row) == d, "wrong column count")
                require(all(type(x) is int for x in row), "nonintegral entry")

    for label, basis in enumerate(kernel):
        for i in range(c):
            for j in range(c):
                require(basis[i][j] == int(c * i + j == label), "incorrect corner")
        for shift in range(1 - d, d):
            values = [
                basis[i][i + shift]
                for i in range(d)
                if 0 <= i + shift < d
            ]
            for _ in range(max(c - abs(shift), 0)):
                values = [b - a for a, b in zip(values, values[1:])]
            require(not any(values), "diagonal interpolation failed")

    used = set()
    for measurement in measurements:
        entries = [
            (i, j, x)
            for i, row in enumerate(measurement)
            for j, x in enumerate(row)
            if x
        ]
        outside = [(i, j, x) for i, j, x in entries if i >= c or j >= c]
        require(len(outside) == 1 and outside[0][2] == 1, "invalid outside pivot")
        require(outside[0] not in used, "repeated outside pivot")
        used.add(outside[0])
        for basis in kernel:
            pairing = sum(x * basis[i][j] for i, j, x in entries)
            require(pairing == 0, "measurement does not annihilate the kernel")


def test() -> None:
    count = 0
    for d in range(2, 13):
        for r in range(1, d // 2 + 1):
            data = generate(d, r)
            verify(data)
            require(data["m"] == 4 * r * (d - r), "wrong benchmark")
            count += 1
    for family in ("measurements", "kernel_basis"):
        data = generate(6, 1)
        data[family][0][5][5] += 1
        try:
            verify(data)
        except ValueError:
            continue
        raise RuntimeError(f"tampered {family} accepted")
    print(f"Verified {count} parameter pairs and rejected two altered files.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    command = parser.add_subparsers(dest="action", required=True)
    create = command.add_parser("generate")
    create.add_argument("d", type=int)
    create.add_argument("r", type=int)
    check = command.add_parser("verify")
    check.add_argument("file", type=Path)
    command.add_parser("test")
    args = parser.parse_args()
    if args.action == "test":
        test()
    elif args.action == "generate":
        data = generate(args.d, args.r)
        verify(data)
        print(json.dumps(data, separators=(",", ":")))
    else:
        data = json.loads(args.file.read_text(encoding="utf-8"))
        verify(data)
        print(
            f"Verified {data['m']} measurements with kernel dimension "
            f"{data['kernel_dimension']} for d={data['d']}, r={data['r']}."
        )


if __name__ == "__main__":
    main()
