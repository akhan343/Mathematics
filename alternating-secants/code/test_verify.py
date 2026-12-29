#!/usr/bin/env python3
"""Black-box tests for verify.cpp. Usage: python3 code/test_verify.py build/verify"""

from itertools import combinations
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

CERTS = Path(__file__).resolve().parent.parent / "certificates"


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def bareiss(matrix):
    """Exact determinant over the integers by fraction-free elimination."""
    x = [row[:] for row in matrix]
    n = len(x)
    sign = previous = 1
    for k in range(n - 1):
        pivot = next((r for r in range(k, n) if x[r][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            x[pivot], x[k] = x[k], x[pivot]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                y = x[k][k] * x[i][j] - x[k][j] * x[i][k]
                x[i][j], remainder = divmod(y, previous)
                check(not remainder, "inexact Bareiss division")
        previous = x[k][k]
    return sign * x[-1][-1]


def replay_ordinary(path, expected_order):
    """Independent integer check using slot replacement, not cofactors."""
    data = iter(map(int, path.read_text().split()))
    p, n, t, a, b, c, m, residue = (next(data) for _ in range(8))
    check((a, b, c, m) == (0, 0, 0, expected_order), "unexpected header")
    planes = []
    for _ in range(t):
        check(next(data) == 0, "expected ordinary plane")
        planes.append([[next(data) for _ in range(p)] for _ in range(n)])
    all_rows = list(combinations(range(n), p))
    rows = [all_rows[next(data)] for _ in range(m)]
    cols = [next(data) for _ in range(m)]
    check(next(data, None) is None, "trailing data")

    def derivative(row, col):
        plane_slot, e = divmod(col, n)
        plane, slot = divmod(plane_slot, p)
        submatrix = [planes[plane][i][:] for i in row]
        for i, coordinate in enumerate(row):
            submatrix[i][slot] = int(coordinate == e)
        return bareiss(submatrix)

    d = bareiss([[derivative(row, col) for col in cols] for row in rows])
    check(d % 251 == residue and residue != 0, "integer replay mismatch")
    print(f"Bareiss OK {path.name} order={m} det_mod_251={residue}")


def triangular(p, n, m):
    """A reversed-row triangular minor with a prescribed sign.

    Each plane is obtained by applying a common lower unitriangular matrix
    to a coordinate plane. Replace its first slot by the corresponding
    coordinate vector. Relative to lex order every resulting wedge has
    leading coefficient 1 at its original tuple.
    """
    tuples = list(combinations(range(n), p))[:m]
    check(len(tuples) == m, "synthetic problem too large")
    det = (-1) ** (m * (m - 1) // 2) % 251
    data = [p, n, m, 0, 0, 0, m, det]
    for row in tuples:
        data.append(0)
        for i in range(n):
            for j in row:
                data.append(0 if i < j else 1 if i == j else (i + 17*j + 187) % 251)
    data.extend(reversed(range(m)))
    data.extend(t*p*n + row[0] for t, row in enumerate(tuples))
    return data


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    exe = Path(sys.argv[1]).resolve()

    def run(path, error=None):
        result = subprocess.run([exe, path], capture_output=True, text=True)
        if error is None:
            check(result.returncode == 0 and result.stdout.startswith("OK "), result.stderr)
        else:
            check(result.returncode == 1 and error in result.stderr,
                  f"expected rejection for {error}, got {result}")

    for p, n, s, m in [(3, 7, 3, 34), (4, 8, 3, 50), (4, 8, 4, 64), (3, 9, 4, 74)]:
        path = CERTS / f"g-{p}-{n}-{s}.txt"
        replay_ordinary(path, m)
        run(path)

    with TemporaryDirectory() as folder:
        path = Path(folder) / "test.txt"

        def test(data, error=None):
            path.write_text(" ".join(map(str, data)) + "\n")
            run(path, error)

        for p, n, m in [(3, 13, 256), (3, 13, 257), (4, 13, 513), (5, 10, 31), (7, 14, 25)]:
            test(triangular(p, n, m))
            print(f"Triangular OK p={p} n={n} order={m}")

        data = triangular(3, 6, 4)
        for idx, value, reason in [
            (7, 0, "invalid determinant"), (7, 2, "determinant 1 differs"),
            (8, 1, "empty block"), (9, 251, "invalid entry"),
            (9, -1, "invalid entry"), (-8, data[-7], "duplicate row"),
            (-8, 20, "invalid row index"), (-1, data[-2], "duplicate column"),
            (-1, 72, "invalid column index")
        ]:
            x = data[:]
            x[idx] = value
            test(x, reason)
        test(data[:-1], "missing column index")
        test(data + [1], "trailing data")
        # Tag 1 means missing the first two coordinates. The first
        # eligible tuple is (0,1,2), and tuple (0,2,3) has index 4.
        tagged = [3, 6, 1, 2, 0, 0, 1, 1, 1]
        tagged.extend(int(i == j + 2) for i in range(6) for j in range(3))
        tagged.extend([4, 12])  # columns e2,e3,e4 with slot 2 replaced by e0
        test(tagged)
        test(tagged[:-1] + [14], "invalid replacement coordinate")
        test(tagged[:-2] + [0, 12], "determinant 0 differs")
        x = tagged[:]
        x[9] = 1
        test(x, "violates zero constraints")
        x = tagged[:]
        x[15] = 0
        test(x, "full column rank")
        test([-4, *tagged[:6], 0, *tagged[6:]])
        # One more block. From the frame (e0,e2,e4,e5), replacing the last
        # vector by e6 produces the first eligible tuple (0,2,4,6).
        four = [-4, 4, 8, 1, 2, 2, 2, 2, 1, 1, 4]
        four.extend(int(i == j) for i in range(8) for j in (0, 2, 4, 5))
        four.extend([0, 30])
        test(four)
        test(four[:-1] + [29], "invalid replacement coordinate")
        test(four[:-2] + [16, 30], "invalid row index")
        test([-7, *four[1:]], "unrecognized format marker")
        print("Three- and four-block checks and 18 malformed or false certificates OK")

        # A carrier with first three vectors in the complement of A.
        # Replacing slot 3 by e_0 produces e_8 ^ e_9 ^ e_10 ^ e_0.
        carrier = [-5,4,12,1,8,0,0,0,1,250,0,2]
        carrier.extend(int(i == j) for i in range(12) for j in (8,9,10,0))
        carrier.extend([list(combinations(range(12),4)).index((0,8,9,10)),36])
        test(carrier)
        partial = carrier[:]
        partial[11] = 1
        test(partial)
        test(partial[:-1] + [8], "invalid partial replacement")
        test(carrier[:-1] + [44], "carrier replacement")
        for index, replacement, reason in [
            (4,0,"carrier requires a different nonempty block"),
            (4,7,"invalid mixed block widths"),
            (10,1,"carrier requires a different nonempty block"),
            (11,3,"invalid kind"),
            (12,1,"invalid carrier support"),
            (15,0,"carrier lacks transverse column"),
        ]:
            x = carrier[:]
            x[index] = replacement
            test(x, reason)

        # A B-tagged carrier uses only the first three replacement slots.
        tagged_carrier = [-5,4,20,1,8,8,0,0,1,250,2,2]
        tagged_carrier.extend(int(i == j) for i in range(20) for j in (16,17,18,0))
        rows = [r for r in combinations(range(20),4)
                if r[0] < 8 and any(8 <= i < 16 for i in r)]
        tagged_carrier.extend([rows.index((0,8,17,18)),8])
        test(tagged_carrier)
        test(tagged_carrier[:-1] + [68], "carrier replacement")
        print("Three mixed-kind checks and nine malformed certificates OK")

        # Cubic carriers on one two-coordinate block, tagged by the other.
        # At n=5 only e_4 remains for both initial slots. The frame itself
        # drops rank but replacing the first slot recovers a nonzero wedge.
        cubic_rows = [r for r in combinations(range(5), 3)
                      if r[0] < 2 and any(2 <= i < 4 for i in r)]
        for kind, tag, transverse, new, residue in [(2, 2, 0, 2, 1), (3, 1, 2, 0, 250)]:
            frame = [-5, 3, 5, 1, 2, 2, 0, 0, 1, residue, tag, kind]
            frame.extend(int(i == j) for i in range(5) for j in (4, 4, transverse))
            frame.extend([cubic_rows.index((0, 2, 4)), new])
            test(frame)
            test(frame[:-1] + [10 + new], "carrier replacement")
            test(frame[:2] + [6] + frame[3:-2] + [0, 0, 0] + frame[-2:], "full column rank")
        print("Two cubic rank-drop checks and four malformed certificates OK")

        # The fifth tag is a partial frame. Its unique allowed slot,
        # replaced by e_20, produces the first five-block row.
        five = [-6, 5, 25, 1, 5, 5, 5, 5, 5, 1, 1, 5, 1]
        five.extend(int(i == j) for i in range(25) for j in (0, 5, 10, 15, 16))
        five.extend([0, 120])
        test(five)
        test(five[:-1] + [20], "invalid partial replacement")
        test(five[:-2] + [3125, 120], "invalid row index")
        test(five[:4] + [4] + five[5:], "invalid quintic block widths")
        test([-6, 4, *five[2:]], "five-width records require degree five")
        print("Five-block check and four malformed certificates OK")


if __name__ == "__main__":
    main()
