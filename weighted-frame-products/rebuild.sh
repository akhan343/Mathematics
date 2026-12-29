#!/bin/sh
# Rebuild only this project in a fresh directory using the pinned dependency cache.
set -eu
cd "$(dirname "$0")"
root=$PWD
records=${RECORDS:-"$root/logs"}
cache=$(cd .lake/packages && pwd -P)
dir=$(mktemp -d "${TMPDIR:-/tmp}/fr09-clean.XXXXXXXX")
printf 'Clean working directory %s\n' "$dir"
cp -R FR09 FR09.lean Audit.lean lakefile.toml lake-manifest.json lean-toolchain "$dir/"
mkdir -p "$dir/.lake" "$records"
ln -s "$cache" "$dir/.lake/packages"
cd "$dir"
{
  date -u
  lean --version
  lake --version
  echo 'Clean project build using cached dependency packages'
  echo 'LEAN_NUM_THREADS=2 lake build'
  LEAN_NUM_THREADS=2 lake build
  echo 'Build exit 0'
} > "$records/build.txt" 2>&1
lake env lean Audit.lean > "$records/axioms.txt" 2>&1
tail -1 "$records/axioms.txt"
if test "${1:-}" = "--build-only"; then exit 0; fi
{
  date -u
  replay_kernel () {
    echo "LEAN_NUM_THREADS=1 lake env $1 --verbose FR09"
    LEAN_NUM_THREADS=1 lake env "$1" --verbose FR09
    echo "$1 exit 0"
  }
  replay_kernel leanchecker
  replay_kernel leanchecker-paranoid
  date -u
} > "$records/kernel.txt" 2>&1
echo 'All checks passed.'
