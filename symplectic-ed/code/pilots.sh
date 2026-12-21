#!/bin/sh
# Optional exploratory runs. These programs do not generate proof inputs.
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
python3 - <<'PY'
import platform
import resource
import subprocess
import sys
import time
import flint
import numpy
print(platform.platform(), sys.version, "numpy", numpy.__version__, "python-flint", flint.__version__, flush=True)
for script in ("pilot_newton.py", "pilot_asymmetric.py", "pilot_dense.py"):
    print(script, flush=True)
    start = time.monotonic()
    subprocess.run([sys.executable, script], check=True)
    print("seconds", time.monotonic()-start, "maxrss so far", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, flush=True)
PY
