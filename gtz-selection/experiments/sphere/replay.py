"""Exact proof replay for the spherical rank-three result. Requires Python 3.11+
and a C++20 compiler with signed 128-bit integers.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
MANIFEST = HERE.parents[1] / "certificates" / "sphere.txt"
FIELD = "x y z bytes boxes triangles cuts pairs subdivisions redundant sha256".split()


def indices():
    """Covers 1/3+1/2000 <= x <= 3/4, x >= y >= abs(z)."""
    for i in range(10, 24):
        for j in range(i+1):
            for k in range(-j-1, j+1):
                yield i, j, k


def name(t):
    return "%d-%d-%d.bin" % t


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def compile_program(source, target, sanitize=False):
    command = [os.environ.get("CXX", "c++"), "-std=c++20", "-O3"]
    if sanitize:
        command.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    subprocess.run([*command, HERE / source, "-o", target], check=True)


def run(args, directory):
    todo = list(indices())
    if len(todo) != len(set(todo)) or len(todo) != 4760:
        raise ValueError("base cover size")
    root = Path(directory)
    check = root / "check"
    compile_program("check.cpp", check, args.sanitize)
    search = root / "search"
    expected = {}
    if args.archive:
        archive = zipfile.ZipFile(args.archive)
        if sorted(archive.namelist()) != sorted(map(name, todo)):
            raise ValueError("missing, duplicate or extra certificate")
    if args.archive or (args.directory and not args.new_manifest):
        records = MANIFEST.read_text().splitlines()
        if records[0].split() != FIELD:
            raise ValueError("bad header")
        for t, rec in zip(todo, records[1:], strict=True):
            if tuple(map(int, rec.split()[:3])) != t:
                raise ValueError("manifest order")
            expected[t] = rec
    if not (args.archive or args.directory):
        compile_program("search.cpp", search)
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)

    def one(t):
        v = list(map(str, t))
        path = root / name(t)
        if args.archive:
            with archive.open(name(t)) as f, path.open("wb") as out:
                shutil.copyfileobj(f, out)
        elif args.directory:
            path = args.directory / name(t)
        else:
            subprocess.run([search, *v, path], check=True, stdout=subprocess.DEVNULL)
        proc = subprocess.run([check, *v, path], check=True, text=True, stdout=subprocess.PIPE)
        row = proc.stdout.split()
        if row[:3] != v or len(row) != len(FIELD)-1 or int(row[3]) != path.stat().st_size:
            raise ValueError(f"incorrect proof length or index {t}")
        rec = " ".join(row+[digest(path)])
        if t in expected and rec != expected[t]:
            raise ValueError(f"manifest mismatch {t}")
        if args.keep:
            shutil.copyfile(path, args.keep / name(t))
        if not args.directory:
            path.unlink()
        return rec

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(one, todo))
    if args.archive:
        archive.close()
    data = "\n".join([" ".join(FIELD)] + rows) + "\n"
    if args.new_manifest:
        args.new_manifest.write_text(data)
    print("verified regions", len(rows))
    for i, col in enumerate(FIELD[3:-1], start=3):
        print(col, sum(int(line.split()[i]) for line in rows))
    print("manifest sha256", hashlib.sha256(data.encode("ascii")).hexdigest())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group()
    source.add_argument("--archive", type=Path, help="verify the original archive")
    source.add_argument("--directory", type=Path, help="verify an unpacked certificate set")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--keep", type=Path, help="write a copy of all verified certificates")
    p.add_argument("--new-manifest", type=Path, help="write the manifest of this run")
    p.add_argument("--sanitize", action="store_true", help="check for undefined behavior")
    options = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="sphere-") as d:
        run(options, d)
