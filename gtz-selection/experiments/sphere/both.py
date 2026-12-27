"""Replay the spherical proof with both independent checkers, regenerating as needed."""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLISHED = HERE.parents[1]/"certificates"/"sphere.txt"


def run(program, *args):
    subprocess.run([sys.executable, "-IB", str(HERE/program), *map(str, args)], check=True)


def verify(archive, jobs):
    with tempfile.TemporaryDirectory(prefix="sphere-replay-") as tmp:
        base = Path(tmp)
        if archive.is_file():
            run("replay.py", "--archive", archive, "--jobs", jobs)
            run("second.py", archive, "--jobs", jobs)
        else:
            trees, manifest = base/"trees", base/"manifest.txt"
            run("replay.py", "--jobs", jobs, "--keep", trees, "--new-manifest", manifest)
            print("Same bytes as archived run", manifest.read_bytes() == PUBLISHED.read_bytes(), flush=True)
            run("second.py", trees, "--jobs", jobs, "--manifest", manifest)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--archive", type=Path, default=HERE.parents[1]/"RA18-Sphere.zip")
    args = p.parse_args()
    verify(args.archive, args.jobs)
