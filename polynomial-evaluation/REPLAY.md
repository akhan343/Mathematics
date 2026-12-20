# Earlier results and reproducible replays

The general obstruction compiles without any of the external work described here. The bridge and its imports are a separate experiment. Run these commands from the Lake root with the primary project already built.

## Minrui Xu

The [pinned version](https://github.com/nuodeng33/open-math-lean-studies/tree/f9a29f6b804ae5a03f105dfb6c8f448d879fd647) accompanied the [second version of the paper](https://doi.org/10.5281/zenodo.24690891). It uses Lean 4.24.0. The local build used Lean 4.37.0-rc1 throughout.

```sh
set -eu
base=polynomial-evaluation
if test -f lean/MF25.lean; then base=.; fi
work=$(mktemp -d)
pin=f9a29f6b804ae5a03f105dfb6c8f448d879fd647
curl -fsSL "https://codeload.github.com/nuodeng33/open-math-lean-studies/tar.gz/$pin" -o "$work/xu.tar.gz"
echo "ead4c6e138269e9e9af422d19290b50b4827fc177d3d0a602a874611426f5f45  $work/xu.tar.gz" | shasum -a 256 -c -
mkdir "$work/xu"
tar -xzf "$work/xu.tar.gz" -C "$work/xu" --strip-components=1
python3 -I "$base/code/replay_xu.py" "$work/xu" "$work/build"
```

The [script](code/replay_xu.py) verifies SHA-256 hashes for all 82 input modules against the [port manifest](code/xu-port.json), applies explicit edits in 12 files in a fresh directory, builds the dependency graph with two workers and runs [Bridge.lean](lean/Bridge.lean). Each entry contains the original file hash and a sequence of replacements. Each replacement gives the first zero-based line, the exclusive end line and the new text. The edits accommodate changes in elaboration, tactic names, computability annotations and resource limits. The script does not change the original checkout. It leaves per-module compiler logs alongside the locally built objects. GitHub may re-encode archives. The recorded archive hash identifies the exact download used here.

The [recorded clean build](logs/xu-replay.txt) includes axiom reports for the two bridge conclusions, Xu's hypersurface cover and the two exact-cost theorems. No theorem in the primary library imports this replay. It is a port, without a claim of bitwise identity to the original toolchain build.

Additional external arithmetic checks use the same extracted archive. Only the classification script below needs NumPy.

```sh
src="$work/xu/MultiplicationBudget"
python3 -I "$src/degree30/verify.py"
python3 -I "$src/degree32/classify.py"
python3 -I "$src/degree32/cubic/verify.py"
```

The runs gave the [degree-30 ball and contraction inequalities](logs/xu-thirty.txt), the [chart dimension and modular minor table](logs/xu-classify.txt) and the [degree-32 cubic ball](logs/xu-cubic.txt). In particular the three full-rank determinants are 48, 30 and 59 modulo 101. The upper bounds on the remaining families use algebraic arguments. Low rank at selected points does not validate any upper bound.

## Danilo Hernandez

The finite check script is archived with the [asymptotic solution](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/hernandez-mf25-2026-12-01). This replay used the script at the indicated hash. It uses only the Python standard library.

```sh
work=$(mktemp -d)
url=https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/hernandez-mf25-2026-12-01
curl -fsSL "$url/verify_mf25.py" -o "$work/verify.py"
echo "831c3c51e2e7b630afb6da6416413fba63b935464817188f02f9b5a834014f83  $work/verify.py" | shasum -a 256 -c -
python3 -I "$work/verify.py"
```

[Output](logs/hernandez.txt) records monomial, rank, product-count and sampled derivative tests. These are finite examples. The infinite asymptotic theorem is cited as previous work and its Lean proof was not rebuilt here.

## Five products

[code/five.py](code/five.py) is a fresh Fraction implementation of the arithmetic in the [MF-25 proof](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md#five-products-cover-degree-20-exactly). It computes the formal inverse square-root series from its defining product equation, solves the Laurent constraint, divides by the monic quartic, reconstructs the scalar quadratic and enumerates possible output degrees above 20. Its [log](logs/five.txt) records strict signs at the base point. The continuity and dimension arguments for $d(5)=20$ are in the cited proof. The replay is confined to the finite arithmetic.
