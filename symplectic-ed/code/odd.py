"""Split the filtered minor certificate at the sign on pair 3 (one-based).
Run check_filtered.py to verify the pivots independently before using this.
"""
from collections import Counter
import hashlib
import itertools
import json
from math import comb
from pathlib import Path
import platform
import resource
import sys
import time
import flint

from check_filtered import check, slice_basis


def count():
    start = time.monotonic()
    data = (Path(__file__).resolve().parents[1] / "certificates" / "filtered.json").read_bytes()
    cert = json.loads(data)
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__)
    print("SHA-256", hashlib.sha256(data).hexdigest())
    check(cert["diagonal"] == list(range(1, 9)) and cert["prime"] == 1009, "input")
    _, basis = slice_basis()
    sign = []
    for a in basis:
        parity = {int((i % 4 == 2) != (j % 4 == 2)) for i in range(8) for j in range(8) if a[i, j]}
        check(len(parity) == 1, "nonhomogeneous coordinate")
        sign.append(parity.pop())
    print("retained variables by parity", Counter(sign))
    check(sum(sign) == 12 and len(sign) == 32, "dimensions")
    print("degree | columns even/odd | pivots even/odd | cumulative free even/odd")
    total = Counter()
    for d in range(6):
        mask = int.from_bytes(bytes.fromhex(cert["pivots"].get(str(d), "")), "little")
        cols, pivots = Counter(), Counter()
        if d == 4:
            previous = set()
        for i, t in enumerate(itertools.combinations_with_replacement(range(32), d)):
            weight = sum(sign[j] for j in t) % 2
            cols[weight] += 1
            if d == 5:
                used = any(t[:j]+t[j+1:] in previous for j in range(5))
            else:
                used = (mask >> i) & 1
            if used:
                if d == 4:
                    previous.add(t)
                pivots[weight] += 1
        check(sum(pivots.values()) == (mask.bit_count() if d < 5 else cert["products"]), "count")
        check(cols[1] == sum(comb(11+j,j)*comb(19+d-j,d-j) for j in range(1,d+1,2)), "odd columns")
        total += cols-pivots
        print(d, "|", cols[0], cols[1], "|", pivots[0], pivots[1], "|", total[0], total[1])
        if d == 4:
            check(sum(total.values()) == 15195, "degree four")
    check(sum(total.values()) == 48028, "degree five")
    print("odd deficit at the conjectured degree through degree five >=", 31744-total[1])
    print("No randomness or root search. Bounds on filtered pieces only.")
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    count()
