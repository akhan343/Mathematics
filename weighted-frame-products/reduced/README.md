# Completing the interval through 8,192

[The final finite reduction](../FR09/Extended.lean) proves in Lean that the interval claim is equivalent to existence for [437 specified odd integers](../FR09/Residual.lean). They require 156 records from the original batches, the record at 6,425 from the extra full grids, and 280 reduced grids. The project supplies a computer-assisted proof of these remaining cases. Their integer calculations remain external to Lean.

For redundancy, the programs also check all inputs to [an earlier reduction](../FR09/Scope.lean) to [995 integers](../FR09/Needed.lean). These were the odd dimensions absent from the first combined list. The larger archive breaks down as follows.

| Inputs used | Dimensions | Check |
|---|---:|---|
| [Original grid batches](../computation/data) | 459 | [Full verifier](../computation/verify.cpp) |
| [Additional full grids](full) | 3 | Same verifier at 4,131, 6,425 and 7,803 |
| [Invariant grids](candidates) | 533 | [Reduced verifier](verify.cpp) |

The first row uses a subset of the original 2,612 records. The original record for 8,189 is unnecessary in this proof since that dimension is $19\cdot431$, already covered algebraically. The last two rows correspond to [targets.txt](targets.txt). Some targets already had constructions in the wider comparison table. After adding the 71 two-core proofs to that table there were 362 remaining gaps, all now covered.

## Reproduce

Run these commands from the project root. The two C++17 programs need signed 128-bit integer support. Python 3.10+ suffices without third-party modules. The full grid program is the expensive part.

```sh
c++ -std=c++17 -O3 -Wall -Wextra computation/verify.cpp -o /tmp/fr09-check
c++ -std=c++17 -O3 -Wall -Wextra reduced/verify.cpp -o /tmp/fr09-reduced
python3 computation/replay.py /tmp/fr09-check
python3 reduced/replay.py /tmp/fr09-check /tmp/fr09-reduced
python3 reduced/reference.py --max-k 256
```

The first replay checks every baseline record. The second compares their indices against both Lean lists and the corresponding CSVs, then independently recomputes and compares the exact bounds for the 536 additional records. Require both exit statuses to be zero. The option `--sets-only` on the second script checks the partition alone. The [slow reference](reference.py) uses arbitrary-precision integers, differentiates each factor separately and recomputes the entire shifted Gram residual. Supply individual dimensions such as `python3 reduced/reference.py 4103 4113` or select all with `--max-k 2672`. The largest cases require substantial time and memory in Python.

[Initial replay](../logs/full-replay.txt) · [Extension](../logs/extension.txt) · [Python cross-check](../logs/reduced-reference.txt) · [Integer bounds](bounds.csv) · [Arithmetic proof](arithmetic.md)

## Mathematical scope

The subgroup test excludes a [provably impossible symmetry](../FR09/Obstruction.lean) at repeated prime factors. Each admitted deformation is constant on the multiplier orbits, so real and imaginary readings at one representative of each opposite orbit pair suffice. The [formal analytic criterion](../FR09/Reduced.lean) takes the separation property and exact real inequalities as hypotheses. The file format, orbit checks, rounding and machine-integer bounds are covered by the separate written argument. The latter also gives a small ball of free parameters. Only the existence implication for this reduced criterion is formalized.

Across the 533 rows the number $k$ of real equations ranges from 14 to 2,672. There are 366 instances with scale $h=2^{-4}$, 115 with $2^{-3}$, 43 with $2^{-2}$ and 9 with $2^{-1}$. The largest residual upper bound is $102044/2^{53}$ at 7,763. The largest normalized Gram residual is $35379182180740/2^{52}$ at 4,439, below $1/32$.

## Candidate generation

Install [the scientific packages](../computation/requirements.txt) for this section only. Commands below write new candidate files in a temporary directory. Numerical runs may choose other phases or need more attempts on another machine.

```sh
dest=$(mktemp -d)
python3 reduced/discover.py --validate
python3 reduced/discover.py --output "$dest/candidates" --max-k 2672 > "$dest/diagnostics.csv"
for d in 4131 6425 7803
do
  python3 computation/discover.py "$d" "$d" /tmp/fr09-check "$dest/$d"
done
```

[Diagnostics](diagnostics.csv) retain the successful attempts. Seeds use $d+100000a$ with zero-based attempt number $a$. The archived attempts range from 0 to 3. [Validation](validation.csv) compares the search equations and derivatives on sample dimensions. Neither file enters verification. Candidate selection relies on the two-circulant method of [Iverson, Jasper and Mixon](https://arxiv.org/abs/2410.17379) and Cayley charts as in [Colbrook's certificates](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11).

