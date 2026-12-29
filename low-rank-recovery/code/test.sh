#!/bin/sh
# Deterministic checks only. No network and no optional numerical packages.
set -eu
cd "$(dirname "$0")/.."
python3 -V
python3 -B code/test_arithmetic.py
python3 -B code/arithmetic.py 4 1
python3 -B code/test_bounds.py -v
python3 -B code/interpolation.py test
python3 -B code/seven.py
python3 -B code/projection.py
python3 -B code/words.py --limit 513
python3 -B code/seven_components.py
python3 -B code/ten.py --test
(
  cd code/examples
  python3 -B discover.py
  python3 -B verify.py four.json six.json eight.json twelve.json sixteen.json
  python3 -B test_examples.py -v
  python3 -B emit_six.py | diff - ../../lean/RA17/Six/Rows.lean
)
(
  cd code/discovery
  python3 -B verify.py
  python3 -B eliminate.py
  python3 -B test_discovery.py -v
)
echo "All deterministic replays passed."
