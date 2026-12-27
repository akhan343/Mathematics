"""Negative tests bypassing archive digests, for second.cpp only."""
from argparse import ArgumentParser
import os
from pathlib import Path
from struct import pack, unpack_from
from subprocess import run
from tempfile import TemporaryDirectory
from zipfile import ZipFile


def test(archive, tmp):
    exe = tmp/"second"
    run([os.environ.get("CXX", "c++"), "-std=c++20", "-O2",
         "-fsanitize=undefined", "-fno-sanitize-recover=all",
         Path(__file__).with_name("second.cpp"), "-o", exe], check=True)
    with ZipFile(archive) as trees:
        simple = trees.read("12-12-11.bin")
        nested = trees.read("15-10-3.bin")
    first, other = ("12", "12", "11"), ("15", "10", "3")
    data = tmp/"proposal"
    count = 0

    def exercise(box, proposed, why=""):
        nonlocal count
        data.write_bytes(proposed)
        result = run([exe, *box, data], capture_output=True, text=True)
        if result.returncode != (2 if why else 0) or why not in result.stderr:
            raise ArithmeticError((box, why, result.returncode, result.stderr))
        if why:
            print(result.stderr.strip())
            count += 1

    exercise(first, simple)
    exercise(other, nested)
    # A different valid separating functional, using the largest positive
    # integer fields. This checks that acceptance does not require a hash.
    exercise(first, b"C"+pack("<7i", *([2**31-1]*7)))
    exercise(("13", "11", "13"), simple, "index domain")
    exercise(first, simple[0:1], "tree ended")
    exercise(first, b"X", "parameter box remains feasible")
    exercise(first, b"C"+bytes(28), "mass support")
    exercise(first, simple[:25]+pack("<i", -(2**31)), "direction could not")
    exercise(first, b"C"+pack("<7i", *([0]*6+[2**31-1])), "mass support")
    exercise(other, nested+b"R", "trailing")
    exercise(other, b"N"+b"R"*64, "tree ended")
    exercise(other, b"N"+b"X"*64, "fourth triangle remains feasible")
    exercise(other, b"N"+b"S"*40, "tile nesting")
    exercise(other, b"N"+bytes(64), "redundant proposal grammar")
    exercise(other, nested[:-8], "tree ended")
    k = 0
    while nested[k] != ord("P"):
        k += 29 if nested[k] == ord("C") else 1
    a, b = unpack_from("<ii", nested, k+25)
    for s, t, message in ((0, 0, "joint allowance"), (-1, b, "threshold sign"),
                          (a//2, b//2, "joint eigenvalue")):
        exercise(other, nested[:k+25]+pack("<ii", s, t)+nested[k+33:], message)
    print("Two baseline trees and an alternative accepted,", count, "invalid inputs rejected")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as working:
        test(args.archive, Path(working))
