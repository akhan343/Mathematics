#!/bin/sh
# Run from any working directory. The optional argument is the pinned archive.
set -eu
cd "$(dirname "$0")"
python3 -I prepare.py "$@"
lean --version
lake --version
python3 --version
lake build
lake env lean --trust=0 Audit.lean
for f in LineExamples.lean Examples.lean Sequence.lean
do
    echo "Testing $f"
    lake env lean --trust=0 "$f"
done
python3 -I sieve/check.py | diff -u sieve/result.txt -
echo "Integer sieve matched"
LEAN_NUM_THREADS=2 lake env leanchecker -v Transfer
echo "Local kernel replay passed"
