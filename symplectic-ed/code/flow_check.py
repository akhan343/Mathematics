"""Reproduce and compare the Lean matrices for the four diagonal orbit classes."""
from pathlib import Path
import platform
import resource
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent


def run(*args):
    start = time.monotonic()
    print("+ python3", *args, flush=True)
    subprocess.run([sys.executable, *args], cwd=HERE, check=True)
    print("elapsed seconds", round(time.monotonic()-start, 3), flush=True)


if __name__ == "__main__":
    print("Python", platform.python_version(), "on", platform.platform(), flush=True)
    print("Fixed inputs, no random choices. The Lean checker uses only its embedded tables.")
    run("flow_orbit_generate.py", "--display-selectors")
    with tempfile.TemporaryDirectory(prefix="sp03-free-") as directory:
        run("flow_free_generate.py", "--output-dir", directory)
        run("flow_free_generate.py", "--verify-dir", directory)
        run("flow_free_lean.py", directory)
    print("maximum child RSS (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print("All four orbit classes reproduced.")
