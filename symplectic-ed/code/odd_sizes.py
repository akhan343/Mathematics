"""Combinatorial sizes of the unreduced odd rank test. No rank evaluation."""
from math import comb
import platform
import resource
import sys
import time


def words(d):
    return sum(comb(23+j,j)*comb(40+d-j,d-j) for j in range(1,d+1,2))


def rows(h):
    return 24*(comb(64+h,h)-words(h)) + 40*words(h)


if __name__ == "__main__":
    t = time.monotonic()
    print(sys.version.split()[0], platform.system(), "integer arithmetic, no random inputs or roots")
    print("h, number of odd rows, ambient odd columns through h+2")
    for h in range(9):
        print(h, rows(h), words(h+2))
    print("dimension lower bound from the separate 31186-root certificate", (31186-2176)//2)
    print("gain lower bound at d>=5, h<=5", words(7)-rows(5))
    if not ((31186-2176)//2 > 7416 and words(7)-rows(5)>31744):
        raise ArithmeticError("parameter check failed")
    print("seconds", time.monotonic()-t, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
