# Paired rows and small positive permanents of sign matrices

**Partial results on [AC-11](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/arithmetic-and-complexity/AC-11/README.md). The all-orders conjecture remains open in this work.** For sign matrices of order $n$, put $q_n=2^{n-\lfloor\log_2(n+1)\rfloor}$. The positive minimum is at least $q_n$. No argument here establishes attainment for all $n$ or an order where it fails.

[Paper](permanent.pdf) · [LaTeX](permanent.tex) · [Lean library](lean/AC11.lean) · [Verification report](REPORT.md) · [Research log and literature](RESEARCH.md) · [Issue draft](ISSUE.md) · [Hexagon notes](HEXAGON.md)

## Results

Lean proves the unrestricted minimum for every order 1–15 and the unconditional upper bound $p_n\le 2^{n-3}$ for every even $n\ge20$. See `AC11.Small.through15` and `AC11.Seed.upper15`.

- Let $H$ be the largest $h\le n$ with $\lfloor\log_2(n+1)\rfloor$ ones in binary. A sign matrix with odd normalized permanent can have at most $\lfloor H/2\rfloor$ disjoint equal row pairs, even up to sign. The threshold is sharp for **odd quotient**, with arbitrary entries on the prescribed pairs. A written proof gives gcd $q_n$ for the positive values of odd quotient in the maximally paired family.
- Exact complete-matrix computations produce **positive permanent $q_n$ and maximum pairing at every order 1–40**. This is a structural table. [Yair Lavi](https://yair-lavi.com/mincs-list/conjecture-36/) reports unrestricted examples through 48. Those additional files were unavailable to this investigation. The [Colbrook certificates](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-arithmetic-2026-09-11) through 35 are included and were recomputed.
- Two explicit borders preserve or double the permanent under different simultaneous row and column symmetries. The resulting matrices need not retain the pairs.
- From any seed of order $a$ with one distinguished column and all others in identical pairs, one can attain $2^{2t+4}\operatorname{per}(A)$ at order $a+2t+3$ for every $t\ge1$. With our order-31 seed this gives **$p_n\le2^{n-4}$ for every even $n\ge36$**. This is twice the conjectured minimum through order 62. The multiplier identity is in Lean. The order-31 permanent is an external exact computation and an explicit premise of `AC11.Seed.upper31`.
- The parity filter, a matching completion theorem, a free-block density estimate and examples simultaneously maximizing pairing on both sides are detailed in the paper. [The audit](REPORT.md) lists the proof level of each result.

## Reproduce

From the **repository root**, use [Elan](https://github.com/leanprover/elan) with the pinned `lean-toolchain` and `lake-manifest.json`. Lake needs access to the pinned dependencies on first use. The standalone source export uses the same lockfile.

```sh
lake exe cache get
lake build AC11
lake env lean sign-permanent/lean/AuditAC11.lean
```

The default `lake build` also builds AC11. The Mathematics workspace has additional default projects and a separate `lake env lean Audit.lean`. The isolated export builds only AC11. The audit prints definitions, theorem signatures and axiom dependencies, then checks every imported declaration in the AC11 modules. See [versions](logs/versions.txt), [build](logs/build.txt) and [audit](logs/axioms.txt).

From **this directory** the scripts use Bash, Python 3.11 or newer with assertions enabled, a C++17 compiler with `__int128` and POSIX threads, and `shasum`. No Python packages are required. C++ compilation defaults to `c++` and accepts `CXX`. The test machine used Python 3.15.2 and Apple Clang 21 on arm64.

```sh
./reproduce.sh quick
./reproduce.sh full
./reproduce.sh search
./reproduce.sh pilots
python3 code/audit.py
latexmk -pdf -halt-on-error -interaction=nonstopmode permanent.tex
python3 code/package.py
```

| Command | Scope |
| --- | --- |
| `quick` | Validate data digests, compare generated Lean inputs, run arithmetic and corruption tests, check the binary parity filter, repeat the structured survey, re-evaluate small matrices and reconstruct all Colbrook values from stored residues. |
| `full` | Repeat the tests, recompute all 35 Colbrook residue pairs and the order-34 and order-36 transfers, then independently evaluate every `max`, `new` and `lift` matrix with shifted inclusion-exclusion. This is the complete verification run. |
| `search` | Replay the deterministic searches for our 40 paired witnesses, three alternative witnesses and the eight borders. Compare regenerated files byte for byte. |
| `pilots` | Repeat the two bounded failed discovery runs at 41 and 42. No nonexistence result follows. |
| `code/audit.py` | Check the stored records against the certificate set, CRT endpoints, integer bounds, source files and document links. This does not repeat the exponential sums. |
| `code/package.py` | Write `build/AC11.zip`, an isolated source bundle with the TeX, PDF, code, matrices, lockfile, logs and checksums. From the extracted `AC11` folder run `shasum -a 256 -c SHA256SUMS`. |

The large runs take minutes on the test machine and may take longer elsewhere. The most expensive subset check has 14,693,280,768 grouped states. The final order-36 polarization checks another 34,359,738,368 states. The [full run](logs/full.txt) predates the additional order-36 polarization and stress tests. Those checks are recorded in [the order-36 residues](logs/path36.txt), [stress tests](logs/stress.txt), [quick run](logs/quick.txt) and [consistency checks](logs/consistency.txt). The current full command includes them all except the separate stored-record audit. Reproduction runs use temporary executables and do not overwrite the stored logs. The paper uses AMS-LaTeX, Latin Modern, microtype, geometry, enumitem, booktabs, mathtools, hyperref and TikZ.

## Using the data and constructions

Each matrix text file starts with the order and claimed permanent, then lists one row per line. `maxN.txt` has the maximum number of pairs. `newN.txt` is an earlier result with fewer pairs. `liftN.txt` is a one-row and one-column extension. `seed34.txt` is a three-row extension. `path36.txt` is an order-36 transfer with permanent $2^{32}$, twice the target. [survey.json](certificates/survey.json) stores exact integers for 108 orders. The `best_signed` field compares only the disjoint-rectangle family.

```sh
python3 code/transfer.py 31 33 /tmp/ac11-order100.txt
python3 code/structures.py
python3 code/verify_colbrook.py
```

The first command writes the order-100 matrix of permanent $2^{96}$ from $31+2\cdot33+3=100$. The header is derived from the theorem. The program for the survey checks complete small cases, then uses structural identities for large matrices. The final command uses the saved residues. Use `full` to produce those residues from the input matrices.

The [Colbrook input folder](certificates/colbrook/) contains the 35 matrices, the associated cofactor files and search parameters, with original credit to Matthew J. Colbrook. [The upstream snapshot](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/colbrook-arithmetic-2026-09-11/submitted/NLA_partial_results_submission_package/data/ac11) is pinned in `code/fetch.py`. To recover the data independently, run `python3 code/fetch.py /tmp/ac11-fresh-inputs` with a new destination directory and network access. The script compares SHA-256 digests. All other calculations work offline once the toolchain and dependencies are available.

The proofs, programs and manuscript were generated with GPT-6 through OpenAI Codex. No independent human review is claimed. No submission or external publication has been made.
