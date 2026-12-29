#!/usr/bin/env python3
"""Match verifier output to the cubic bases and examples or quartic bases.

Run from the project root. By default every required file is freshly
verified. --log checks an existing transcript only and does not recheck
its mathematical assertions. No import from discovery or its job list.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import ceil, comb, floor
from pathlib import Path
import subprocess
import sys


@dataclass(frozen=True)
class Case:
    p: int
    n: int
    blocks: tuple
    counts: tuple
    order: int

    def fields(self):
        # Inclusion-exclusion counts tuples meeting every marked block.
        marked = [x for x in self.blocks if x]
        rows = sum((-1)**sum(mask) * comb(self.n - sum(i*j for i, j in zip(mask, marked)), self.p)
                   for mask in product([0, 1], repeat=len(marked)))
        raw_cols = sum(self.counts)*self.n*self.p
        bound = self.counts[0] * (self.p*(self.n-self.p)+1)
        bound += self.p * sum(i*j for i, j in zip(self.blocks, self.counts[1:]))
        if not 0 < self.order <= min(rows, bound):
            raise ValueError(f"inconsistent test specification {self}")
        return dict(p=self.p, n=self.n, planes=sum(self.counts),
                    h=",".join(map(str, self.blocks)), tags=",".join(map(str, self.counts)),
                    rows=rows, raw_cols=raw_cols, bound=bound, order=self.order)


def required():
    """Each minor in the induction, using exactly the Lean m,n indices."""
    def low(n):
        return (9*n*n + 10 - 3*n)//162

    def ordinary(p, n, s, order):
        return f"g-{p}-{n}-{s}.txt", Case(p, n, (0, 0, 0), (s, 0, 0, 0), order)

    # A: the two auxiliary counts bracket saturation, including equality
    # at the upper count for n=16.
    for n in range(10, 37):
        yield ordinary(3, n, low(n), low(n)*(3*n-8))
        yield ordinary(3, n, low(n)+1, comb(n, 3))
    # B: m coordinates outside the first marked block.
    for m in range(3, 30):
        for hi in [False, True]:
            name = f"r1-{m+27}-{'hi' if hi else 'lo'}.txt"
            delta = 27*comb(m, 2) + 351*m + 2925
            order = delta if hi else (3*m+40)*(3*m+73) + 81*low(m)
            yield name, Case(3, m+27, (27, 0, 0), (3*m+40, low(m)+hi, 0, 0), order)
    # C and D: six square cases and the fixed third difference.
    for m in range(6):
        yield f"r2-{m+54}.txt", Case(3, m+54, (27, 27, 0), (81, 3*m+40, 3*m+40, 0), 729*(m+26))
    yield "r3.txt", Case(3, 60, (27, 27, 6), (0, 18, 18, 81), 4374)

    # Other checks, outside TR31.Cubic.Bases. Matching the order in one
    # of the four exceptional cases only verifies its lower bound.
    exceptional = {(3, 7, 3): 34, (3, 9, 4): 74, (4, 8, 3): 50, (4, 8, 4): 64}
    for p, n, ranks in [(3, 6, [2]), (3, 7, [2, 3, 4]), (3, 8, [3, 4]),
                        (3, 9, [3, 4, 5]), (4, 8, [2, 3, 4, 5]), (4, 10, [7])]:
        for s in ranks:
            order = exceptional.get((p, n, s), min(comb(n, p), s*(p*(n-p)+1)))
            yield ordinary(p, n, s, order)


def quartic():
    """Independently compute the orders from differences of binom(n,4).

    Divide M(n)=binom(n,4) by d(n)=4n-15. The remainder M(15/4)
    equals 1155/2048. Round only the first difference of the quotient.
    """
    def quotient(n):
        return (comb(n, 4) - Fraction(1155, 2048)) / (4*n - 15)

    def difference(f, m, k):
        return sum((-1)**(k-i) * comb(k, i) * f(m+8*i) for i in range(k+1))

    def specified(m, k, free, tagged, hi=None):
        n = m + 8*k
        slots = max(3, k)
        widths = (8,)*k + (0,)*(slots-k)
        counts = (free,) + (tagged,)*k + (0,)*(slots-k)
        nominal = (4*n-15)*free + 32*k*tagged
        rows = difference(lambda x: comb(x, 4), m, k)
        if hi is not True and nominal > rows:
            raise ValueError(f"quartic lower count overfills at {m}, {k}")
        if hi is not False and nominal < rows:
            raise ValueError(f"quartic upper count underfills at {m}, {k}")
        return Case(4, n, widths, counts, rows if hi else nominal)

    for label, rounding in [("lo", floor), ("hi", ceil)]:
        def critical(n):
            return rounding(Fraction(comb(n, 4), 4*n-15))

        def first(m):
            return rounding(difference(quotient, m, 1))

        hi = label == "hi"
        for n in range(9, 17):
            yield f"q0-{n}-{label}.txt", specified(n, 0, critical(n), 0, hi)
        for m in range(4, 12):
            a = first(m)
            b = critical(m+8)-a if m < 9 else critical(m)
            yield f"q1-{m}-{label}.txt", specified(m, 1, a, b, hi)
        for m in range(8):
            free = difference(quotient, m, 2)
            if free != 4*m+29:
                raise ValueError("second difference error")
            yield f"q2-{m}-{label}.txt", specified(m, 2, int(free), first(m), hi)
    for m in range(8):
        if difference(quotient, m, 3) != 32:
            raise ValueError("third difference error")
        yield f"q3-{m}.txt", specified(m, 3, 32, 4*m+29)
    yield "q4.txt", specified(0, 4, 0, 32)


def check(lines, directory, cases):
    seen = set()
    for line in lines:
        if not line.strip():
            continue
        prefix, marker, rest = line.rpartition(" p=")
        if not marker or not prefix.startswith("OK "):
            raise ValueError(f"invalid verifier line {line!r}")
        name = Path(prefix[3:]).name
        if name not in cases:
            continue
        if name in seen:
            raise ValueError(f"duplicate record {name}")
        seen.add(name)
        parts = ("p=" + rest).split()
        fields = dict(word.split("=", 1) for word in parts)
        if len(fields) != len(parts):
            raise ValueError(f"duplicate field in {name}")
        case = cases[name]
        for key, value in case.fields().items():
            if fields.get(key) != str(value):
                raise ValueError(f"{name}: expected {key}={value}, saw {fields.get(key)}")
        det = int(fields["det"])
        if not 1 <= det < 251:
            raise ValueError(f"zero or invalid determinant in {name}")
        with (directory / name).open() as data:
            header = tuple(map(int, data.readline().split()))
        marker = (-4,) if len(case.blocks) == 4 else ()
        if header != (*marker, case.p, case.n, sum(case.counts), *case.blocks, case.order, det):
            raise ValueError(f"file header disagrees with transcript in {name}")
    if seen != set(cases):
        raise ValueError(f"missing certificates: {sorted(set(cases)-seen)}")
    print(f"Inventory OK for all {len(cases)} required records", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--log", type=Path, help="audit an existing verifier transcript only")
    group.add_argument("--verify", type=Path, default=Path("build/verify"),
                       help="executable for a fresh determinant replay (default build/verify)")
    parser.add_argument("--directory", type=Path, default=Path("certificates"))
    parser.add_argument("--quartic", action="store_true", help="check the 57 quartic base records")
    args = parser.parse_args()
    cases = dict(quartic() if args.quartic else required())
    if len(cases) != (57 if args.quartic else 129):
        raise ValueError("inventory enumeration error")
    if args.log:
        print("Checking transcript only", file=sys.stderr)
        with args.log.open() as transcript:
            check(transcript, args.directory, cases)
    else:
        command = [args.verify.resolve(), *(args.directory / name for name in cases)]
        with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as proc:
            transcript = []
            for line in proc.stdout:
                print(line, end="", flush=True)
                transcript.append(line)
            if proc.wait() != 0:
                raise RuntimeError("minor verification failed")
        check(transcript, args.directory, cases)


if __name__ == "__main__":
    main()
