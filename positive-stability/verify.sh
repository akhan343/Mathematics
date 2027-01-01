#!/bin/sh
# Run at the repository root with the Python dependencies installed.
set -eu
cd "$(dirname "$0")"
lake build
python3 checks/deps.py
lake env lean Audit.lean
lake env lean Direct.lean
python3 check_literature.py
python3 checks/arcs.py
python3 checks/exact.py
python3 checks/replay.py
python3 checks/precision.py
python3 checks/twodelete.py
python3 checks/circulant.py
python3 checks/mixed.py
python3 checks/transform.py
python3 checks/shifts.py
python3 discovery/row.py
python3 discovery/two_rows.py
echo "Build, direct statement, axiom checks and exact examples passed."
