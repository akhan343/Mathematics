"""Independent spherical replay driver, with optional certificate byte checks.

Run from the project root:
    python3 -IB experiments/sphere/second.py RA18-Sphere.zip --jobs 3
A directory of uncompressed .bin trees can also be used as the first argument.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import product
import os
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
MANIFEST = HERE.parents[1]/"certificates"/"sphere.txt"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def roots():
    # Round x, y, |z| down onto the 1/32 grid. Reflect the last
    # subinterval into its negative counterpart as a separate job.
    answer = set()
    for i, j, h in product(range(24), repeat=3):
        if i >= j >= h and 6000*(i+1) > 2003*32:
            answer.update(((i, j, h), (i, j, -1-h)))
    require(len(answer) == 4760, "cover count")
    return answer


def read_manifest(domain, manifest):
    expected = {}
    for line in manifest.read_text(encoding="ascii").splitlines()[1:]:
        words = line.split()
        require(len(words) == 11, "manifest size")
        key = tuple(map(int, words[:3]))
        require(key not in expected, "duplicate index")
        # Compare only structural counts, since a tighter or earlier proof
        # of emptiness changes the remaining counters.
        expected[key] = (tuple(map(int, words[3:6])), words[10])
    require(set(expected) == domain, "manifest root coverage")
    return expected


def replay(args):
    domain = roots()
    names = {k: '-'.join(map(str, k))+'.bin' for k in domain}
    expected = read_manifest(domain, args.manifest)
    order = sorted(domain, key=lambda key: (-expected[key][0][0], key))
    with TemporaryDirectory() as working:
        build = Path(working)
        program = build/"audit"
        flags = ["-O3", "-std=c++20", "-Wall", "-Wextra"]
        if args.sanitize:
            flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
        compiler = os.environ.get("CXX", "c++")
        run([compiler, *flags, str(HERE/"second.cpp"), "-o", str(program)], check=True)
        if args.trees.is_dir():
            directory = args.trees
            actual = [p.name for p in directory.glob("*.bin")]
        else:
            directory = build
            with ZipFile(args.trees) as archive:
                actual = archive.namelist()
                require(sorted(actual) == sorted(names.values()), "archive coverage")
                for k in order:
                    name = names[k]
                    item = archive.getinfo(name)
                    require(item.file_size == expected[k][0][0], "archive member length")
                    (directory/name).write_bytes(archive.read(name))
        require(sorted(actual) == sorted(names.values()), "file coverage")

        def one(key):
            path = directory/names[key]
            with path.open("rb") as data:
                fingerprint = hashlib.file_digest(data, "sha256").hexdigest()
            require(fingerprint == expected[key][1], f"hash mismatch {key}")
            command = [str(program), *map(str, key), str(path)]
            result = run(command, text=True, stdout=PIPE, stderr=PIPE)
            require(result.returncode == 0, f"{key}: {result.stderr}")
            row = tuple(map(int, result.stdout.split()))
            require(len(row) == 11 and row[:3] == key, f"input mismatch {key}")
            require(row[3:6] == expected[key][0], f"structural mismatch {key}")
            if row[3] > 1_000_000:
                print("verified", *row, flush=True)
            return row

        with ThreadPoolExecutor(max_workers=args.jobs) as engine:
            completed = list(engine.map(one, order))
    require(len(completed) == len(domain), "missing job")
    print("Root boxes", len(completed))
    labels = ("Bytes", "Boxes", "Fourth patches", "Separators", "Joint cuts",
              "Subdivisions", "Redundant proposals")
    for j, label in enumerate(labels, start=3):
        print(label, sum(row[j] for row in completed))
    print("Maximum remaining-direction depth", max(row[-1] for row in completed))


if __name__ == '__main__':
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("trees", type=Path)
    options.add_argument("--manifest", type=Path, default=MANIFEST)
    options.add_argument("--jobs", type=int, default=3)
    options.add_argument("--sanitize", action="store_true")
    replay(options.parse_args())
