"""Verify all eight seed matrices and all their Jacobian preimages mod 17.

Independent of discovery and of any matrix library. Each row of the stored
inverse must map to the corresponding standard basis vector.
"""

import json
import resource
import sys
import time
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "certificates" / "triples.json"
P = 17
N = 6
IDX = range(N)


def transpose(a):
    return list(zip(*a))


def multiply(a, b):
    return [
        [sum(x * y for x, y in zip(row, col)) % P for col in transpose(b)] for row in a
    ]


def add(*terms):
    return [[sum(a[i][j] for a in terms) % P for j in IDX] for i in IDX]


def negative(a):
    return [[-x % P for x in row] for row in a]


def square(entries):
    assert len(entries) == N * N
    assert all(type(x) is int and 0 <= x < P for x in entries)
    return [entries[i * N : i * N + N] for i in IDX]


def check_group(data, twist=None):
    assert len(data["solutions"]) == (4 if twist is None else 2)
    parity = [1, 1, 1, -1, -1, -1]
    previous = None
    u = [[data["datum"][i] if i == j else 0 for j in IDX] for i in IDX]
    form = [[(int(j - i == 3) - int(i - j == 3)) % P for j in IDX] for i in IDX]
    pivots = set()
    for k, sol in enumerate(data["solutions"]):
        x = square(sol["point"])
        assert x[0][1] and x[0][2]
        if twist is None:
            assert all(x[i][j] == x[j][i] for i in IDX for j in IDX)
            assert all(x[i][j] == 0 for i in range(3) for j in range(3, 6))
            assert x[0][0] not in pivots
            pivots.add(x[0][0])
        else:
            signs = parity if twist else [1] * 6
            assert x[0][4]
            assert all(
                x[i][j] == signs[i] * x[j][i] * signs[j] % P for i in IDX for j in IDX
            )
            if previous is not None:
                assert x[0][4] != previous[0][4]
                assert all(
                    x[i][j] == parity[i] * previous[i][j] * parity[j] % P
                    for i in IDX
                    for j in IDX
                )
            previous = x
        jx = multiply(form, x)
        assert multiply(transpose(x), jx) == form
        w = transpose(add(u, negative(x)))
        r = multiply(multiply(w, x), form)
        assert add(r, transpose(r)) == square([0] * 36)
        inv = sol["inverse"]
        assert len(inv) == 36 * 36
        for index in range(36):
            h = square(inv[36 * index : 36 * (index + 1)])
            a = add(
                multiply(transpose(h), jx), multiply(transpose(x), multiply(form, h))
            )
            b = multiply(add(multiply(w, h), negative(multiply(transpose(h), x))), form)
            expected = square([int(i == index) for i in range(36)])
            assert add(a, b, transpose(b)) == expected, (k, index)


def check():
    data = json.loads(SOURCE.read_bytes())
    assert data["prime"] == P and data["datum"] == [8, 6, 0, 13, 10, 3]
    check_group(data)
    dense = json.loads(SOURCE.with_name("dense_triples.json").read_bytes())
    assert dense["prime"] == P and len(dense["pairs"]) == 2
    ordinary, twisted = dense["pairs"]
    assert ordinary["datum"] == [4, 3, 13, 7, 12, 1]
    assert twisted["datum"] == [16, 12, 1, 6, 3, 13]
    check_group(ordinary, False)
    check_group(twisted, True)
    print(
        "Triple replay verified 8 simple seeds at three data and 288 Jacobian preimages mod 17."
    )
    print(
        "Triple replay gives no upper bound. The transport to independent data is in Lean."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    start = time.monotonic()
    check()
    print(
        "Python",
        sys.version.split()[0],
        "seconds",
        time.monotonic() - start,
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )
