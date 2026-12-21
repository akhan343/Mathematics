"""Regression and rejection tests for the diagonal orbit certificate."""
from collections import Counter
from contextlib import redirect_stdout
import io
import platform
import resource
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import time

import flint
import numpy as np
from check_diagonal_orbits import FILE, run


def main():
    start = time.perf_counter()
    print(platform.system(),sys.version.split()[0],"NumPy",np.__version__,
          "python-flint",flint.__version__,"deterministic tests")
    counts, points = run(FILE)
    expected = Counter({0:311,1:20,3:20,5:20,7:20,9:20,11:20,13:16,15:20})
    if counts != expected or points != 12448:
        raise AssertionError("changed orbit counts")
    with np.load(FILE) as doc:
        d = doc["diagonal"]
        z = doc["centers"][doc["stabilizers"]==0][0]
    with TemporaryDirectory() as p:
        def reject(message, diagonal, centers, tags):
            file = Path(p)/"bad.npz"
            np.savez(file,diagonal=diagonal,centers=centers,stabilizers=np.array(tags,dtype=np.uint8))
            try:
                with redirect_stdout(io.StringIO()):
                    run(file)
            except (ValueError, ArithmeticError) as e:
                if str(e) != message:
                    raise
                print("rejected",message)
            else:
                raise AssertionError("accepted "+message)
        reject("separation failed",d,[z,z],[0,0])
        reject("fixed center",d,[z],[1])
        reject("stabilizer type",d,[z],[2])
        reject("cut",np.ones(8,complex),[np.eye(8,dtype=complex)],[0])
    print("seconds",time.perf_counter()-start,"maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
