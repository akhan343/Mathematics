#!/bin/sh
# Run after installing the pinned Lean toolchain. No dependency updates.
set -eu
cd "$(dirname "$0")/.."
lake build
python3 scripts/dependencies.py
lake env lean Audit.lean
lake env lean VerifyTarget.lean
lake env lean KE01SemanticExamples.lean
if [ "${KERNEL_REPLAY:-0}" = 1 ]; then
  lake env leanchecker --fresh --verbose KE01
fi
echo "Build, dependency inventory, target and axiom checks passed."
