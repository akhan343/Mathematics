#!/bin/sh
# Replay the searches. The fixed examples are also checked by verify.sh.
set -eu
cd "$(dirname "$0")/.."
root=$(pwd)
mkdir -p rerun/logs rerun/discovery rerun/reconstruction
# The numerical scripts load shared libraries alongside their own source.
# Work on copies so that the checkout and the archived inputs are unchanged.
cp discovery/*.py rerun/discovery/
cp scaling-4.txt rerun/reconstruction/
export PYTHONDONTWRITEBYTECODE=1
cd rerun
c++ -std=c++17 -O3 -fPIC -shared "$root/discovery/minors.cpp" -o discovery/minors.so
c++ -std=c++17 -O3 -fPIC -shared "$root/discovery/cayley.cpp" -o discovery/signed.so

# Challenge consumes the fresh active.txt. Integer reconstruction below uses
# the archived scaling seed because local solver trajectories can differ.
for script in validate circles search multi skew similarity roots active challenge \
              basins deletions maxmargin branches scaling subscale twodelete \
              cayley pairs complex_pairs bipartite correction frame transform
do
  echo "Running $script"
  python3 "discovery/$script.py" > "logs/$script.txt"
done
echo "Running integer reconstruction"
(cd reconstruction && python3 ../discovery/integer.py) > logs/integer.txt

for script in finite shifts mixed transform_integer
do
  echo "Running $script"
  c++ -std=c++17 -O3 "$root/discovery/$script.cpp" -o "./$script"
  "./$script" > "logs/$script.txt"
done
for script in row two_rows
do
  echo "Running $script"
  python3 "$root/discovery/$script.py" > "logs/$script.txt"
done

echo "Searching the order-five polynomial systems"
c++ -std=c++17 -O3 "$root/discovery/orbits.cpp" -o ./orbit5
for degree in 7 8 9 10
do
  ./orbit5 "$degree" 1 1 1 > "alt$degree"
  python3 "$root/discovery/orbit_lp.py" "alt$degree"
done > logs/orbit_lp.txt 2>&1
python3 "$root/checks/circulant.py" --discover > logs/circulant-discover.txt

echo "Reconstructing interpolation examples"
python3 "$root/checks/mixed.py" --seed-search > logs/mixed-seed.txt
python3 "$root/checks/transform.py" --template > logs/transform-template.txt
for script in mixed shifts transform twodelete
do
  python3 "$root/checks/$script.py" > "logs/$script-exact.txt"
done

# These diagnostics refer to the fixed matrices and the recorded inputs.
for script in precision exact replay arcs
do
  (cd "$root" && python3 "checks/$script.py") > "logs/$script.txt"
done
echo "Replay complete. See rerun/logs/."
