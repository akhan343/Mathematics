#!/usr/bin/env python3
"""Exterior degree five, five-coordinate mixed trace systems. Run from project root."""
from argparse import ArgumentParser
from math import comb
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("Run without -O")

ROOT = Path("certificates/quintic")
# Newton coefficients of a(n) and c(n) at t=0, where n=10+5t+r.
TABLE = (
    ((6, 38, 82, 75, 25), (16, 53, 68, 30, 0)),
    ((14, 55, 97, 80, 25), (4, 38, 64, 30, 0)),
    ((22, 69, 110, 85, 25), (0, 49, 75, 30, 0)),
    ((27, 85, 126, 90, 25), (20, 64, 76, 30, 0)),
    ((42, 111, 145, 95, 25), (7, 44, 67, 30, 0)),
)


def binomial(n, j):
    return (-1)**j * comb(j-n-1, j) if n < 0 else comb(n, j)


def value(coefficients, n):
    t = (n-10)//5
    return sum(x*binomial(t, j) for j, x in enumerate(coefficients))


def full(n):
    return value(TABLE[n % 5][0], n)


def partial(n):
    return value(TABLE[n % 5][1], n)


def M(n):
    return comb(n, 5)


def diff(f, n, h):
    return sum((-1)**j * comb(h, j) * f(n-5*j) for j in range(h+1))


def trace():
    # Check the polynomial identity through degree five on each residue.
    for n in range(10, 40):
        assert full(n)*(5*n-24) + partial(n)*(n-4) == M(n)
    for h, start in enumerate((10, 15, 15, 15, 20, 25)):
        for n in range(start, start+(1 if h == 5 else 5)):
            f = [diff(full, n, h), diff(partial, n, h), 0]
            if h:
                f += [diff(full, n-5, h-1), diff(partial, n-5, h-1), 0]*h
            assert min(f) >= 0
            rank = diff(M, n, h)
            assert rank == f[0]*(5*n-24) + f[1]*(n-4) + sum(
                25*x + 5*y for x, y in zip(f[3::3], f[4::3]))
            yield ROOT/f"tr-{n}-{h}.txt", n, h, f, rank


def check(record, line):
    path, n, h, counts, order = record
    ok, name, *rest = line.split()
    assert ok == "OK" and Path(name) == path
    fields = dict(w.split("=", 1) for w in rest)
    assert len(rest) == len(fields)
    assert fields["p"] == "5" and int(fields["n"]) == n
    assert int(fields["order"]) == order and 1 <= int(fields["det"]) <= 250
    assert list(map(int, fields["groups"].split(","))) == counts+[0]*(15-3*h)
    widths = [5]*min(h, 4)+([n-20] if h == 5 else [0]*(5-h))
    assert list(map(int, fields["h"].split(","))) == widths
    assert int(fields["planes"]) == sum(counts)
    with path.open() as data:
        header = list(map(int, data.readline().split()))
    assert header == [-6, 5, n, sum(counts), *widths, order, int(fields["det"])]


def execute(records, description=__doc__):
    parser = ArgumentParser(description=description)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--discover", type=Path, help="path to discovery executable")
    mode.add_argument("--verify", type=Path, help="path to independently compiled verifier")
    mode.add_argument("--log", type=Path, help="audit transcript and certificate headers only")
    mode.add_argument("--jobs", action="store_true")
    args = parser.parse_args()
    records = list(records())
    if args.discover:
        ROOT.mkdir(parents=True, exist_ok=True)
    if args.log:
        lines = args.log.read_text().splitlines()
        assert len(lines) == len(records)
    for i, record in enumerate(records):
        path, n, h, counts, order = record
        if args.discover:
            for seed in range(42, 50):
                result = subprocess.run([args.discover.resolve(), path, str(n), str(h),
                                         str(seed), *map(str, counts)])
                if result.returncode == 0:
                    break
                if result.returncode != 1:
                    result.check_returncode()
            else:
                raise RuntimeError(f"Failed to find minor for {path}")
        elif args.verify:
            result = subprocess.run([args.verify.resolve(), path], capture_output=True,
                                    text=True, check=True)
            check(record, result.stdout)
            print(result.stdout, end="", flush=True)
        elif args.log:
            check(record, lines[i])
        else:
            print(path, order, *counts)
    if args.log:
        print(len(records), "records agree. Transcript check only.")


if __name__ == "__main__":
    execute(trace)
