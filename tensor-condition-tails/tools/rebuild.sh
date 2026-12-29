#!/bin/sh
# Build in a fresh source tree. Pass the path to an existing set of
# dependency checkouts as the only argument for an offline replay.
set -eu
cd "$(dirname "$0")/.."
root="$PWD"
dst=$(mktemp -d "${TMPDIR:-/tmp}/TR05clean.XXXXXX")
printf 'Fresh project at %s\n' "$dst"
mkdir -p "$dst/.lake" "$dst/logs"
cp -R lean lakefile.toml lake-manifest.json lean-toolchain Audit.lean "$dst/"
if test "$#" = 1; then
  deps=$(cd "$1" && pwd -P)
  ln -s "$deps" "$dst/.lake/packages"
fi
cd "$dst"
export LEAN_NUM_THREADS=1
if test "$#" = 0; then lake exe cache get; fi
lean --version > logs/toolchain.log
lake --version >> logs/toolchain.log
lake build > logs/build.log 2>&1 || { tail -35 logs/build.log; exit 1; }
lake env lean -j1 Audit.lean > logs/axioms.log 2>&1 || { grep 'error' logs/axioms.log; exit 1; }
tail -1 logs/build.log
grep 'Passed. Checked' logs/axioms.log
printf 'Source directory was %s\n' "$root"
