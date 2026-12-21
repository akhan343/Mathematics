"""Verify the 314 free orbits with the independent dyadic checker."""
from pathlib import Path
import sys

import numpy as np
from check_diagonal_orbits import run


def check_free(path):
    data = np.load(path, allow_pickle=False)
    expected = np.array([5+1j, 6+6j, 2-6j, 1-10j, -8-1j, 10-4j, 4+5j, -8+10j]) / 4
    if not np.array_equal(data["diagonal"], expected):
        raise ValueError("unexpected diagonal")
    counts, n = run(path)
    if counts != {0: 314} or n != 10048:
        raise ValueError("expected exactly 314 certified free representatives")
    print("verified 314 free orbits of size 32")


if __name__ == "__main__":
    check_free(Path(sys.argv[1]) if len(sys.argv)>1 else
               Path("certificates/diagonal-free.npz"))

