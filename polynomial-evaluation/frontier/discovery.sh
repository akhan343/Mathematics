#!/bin/sh
# Run with a Python containing NumPy and SciPy. All writes go to a fresh directory.
set -eu
base=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
echo "Discovery scratch $work"
cp "$base"/code/*.py "$base"/code/*.cpp "$work/"
cd "$work"
export PYTHONDONTWRITEBYTECODE=1
for unit in jets dup42 duppoly; do
    clang++ -O3 -std=c++17 -shared -fPIC "$unit.cpp" -o "lib$unit.dylib"
done
python3 problem.py 7 36
python3 seek.py 7 40 121212 20
python3 problem.py 8 48
python3 seek.py 8 52 272725 7
python3 problem.py 9 66
python3 dim.py 9 66 > dims66
python3 seeksel.py 9 66 215655 120 3
python3 regverify.py --refine solution*.json
python3 dup42seek.py 1231234 2400
python3 verify42.py correct42solution*.json
python3 discovery44.py
python3 polyverify.py axes44-replay.json
cmp axes44-replay.json "$base/certificates/axes44.json"
for f in exact42.json reg-solution*.json; do cmp "$f" "$base/certificates/$f"; done
echo 'All five certificate files are byte-identical.'
