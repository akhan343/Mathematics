#!/usr/bin/env python3
"""Run integer checks on complete consecutive or sparse certificate batches."""
import argparse
from pathlib import Path
import subprocess

import algebra
from ranges import dimensions, prime_power


DATA = Path(__file__).resolve().parent / "data"
GROUPS = {"base": (2, 3), "low": (5, 512), "mid": (513, 1024),
          "high": (1025, 1536), "top": (1537, 2048),
          "s1": (2049, 3072), "s2": (3073, 3584), "s3": (3585, 4096)}
for d in [4077, 4096, 8189, 8192]:
    GROUPS[f"x{d}"] = (d, d)


def replay(group, exe):
    first, last = GROUPS[group]
    sparse = group.startswith("s")
    ds = list(dimensions(first, last, sparse))
    lines = (DATA/(group+".txt")).read_text().splitlines(keepends=True)
    if len(ds) != len(lines):
        raise ValueError(f"number of records in {group}")
    got = []
    if sparse:
        for d, line in zip(ds, lines, strict=True):
            log = subprocess.run([exe, str(d), str(d)], input=line, text=True,
                                 stdout=subprocess.PIPE, check=True).stdout
            header, report = log.splitlines()
            if not got:
                got.append(header)
            got.append(report)
    else:
        log = subprocess.run([exe, str(first), str(last)], text=True,
                             input=''.join(lines), stdout=subprocess.PIPE,
                             check=True).stdout
        got = log.splitlines()
    if got != (DATA/(group+".csv")).read_text().splitlines():
        raise ArithmeticError(f"bounds differ in {group}")
    print(f"{group}: {len(ds)} exact checks passed", flush=True)
    return ds


def cover(checked):
    # This checks the integer case split only. See README for the three
    # mathematical implications which justify the unduplicated dimensions.
    done = set(checked)
    done.add(4)
    cases = dict(doubling=0, paley=0, character=0)
    for d in range(2, 4097):
        if d in done:
            continue
        if d % 2 == 0 and d//2 in done:
            cases["doubling"] += 1
        elif prime_power(2*d-1):
            cases["paley"] += 1
        elif d % 2 and prime_power(d):
            cases["character"] += 1
        else:
            raise ValueError(f"missing dimension {d}")
        done.add(d)
    print('Classical additions through 4096', cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("groups", nargs="*")
    args = parser.parse_args()
    checked = []
    algebra.test(algebra.two_circulant([None, 1, 0, 7], [0, 7, 2, 5]))
    print("d=4 algebraic check passed", flush=True)
    for group in args.groups or GROUPS:
        checked.extend(replay(group, args.executable.resolve()))
    print(f"{len(checked)} rectangular Jacobian certificates verified")
    if not args.groups:
        cover(checked)
