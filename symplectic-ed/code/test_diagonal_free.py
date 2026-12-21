"""Negative controls for the new free-orbit certificate. Run from the project."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import platform
import resource
from tempfile import TemporaryDirectory
import time

import flint
import numpy as np
from check_diagonal_free import check_free


def main():
    start = time.perf_counter()
    print("deterministic checks", platform.platform(), platform.python_version(),
          np.__version__, flint.__version__)
    with np.load("certificates/diagonal-free.npz", allow_pickle=False) as a:
        d = a["diagonal"]
        c = a["centers"][0]
    with TemporaryDirectory() as p:
        path = Path(p) / "bad.npz"

        def reject(reason, rows, data=d, tag=0):
            np.savez(path, centers=np.stack(rows), diagonal=data,
                     stabilizers=np.full(len(rows), tag, dtype=np.uint8))
            try:
                with redirect_stdout(StringIO()):
                    check_free(path)
            except (ArithmeticError, ValueError) as err:
                if str(err) != reason:
                    raise
                print("rejected", reason)
                return
            raise AssertionError("accepted damaged certificate")

        reject("unexpected diagonal", [c], d.conj())
        reject("expected exactly 314 certified free representatives", [c])
        reject("fixed center", [c], tag=1)
        reject("separation failed", [c, c.T])
        bad = c.copy()
        bad[2, 1] = complex(float("nan"), 0)
        reject("input", [bad])
    print("seconds", time.perf_counter()-start, "peak RSS (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
