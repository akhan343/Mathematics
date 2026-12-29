# Verification record, 29 December 2026

The [semantic audit](SEMANTICS.md) describes the mathematical scope of the formal statements. In particular the full conjecture is a definition in this repository. No theorem proving that definition is claimed.

## Lake and Lean

The [toolchain](logs/toolchain.log) was Lean 4.37.0-rc1 on arm64 macOS. The package revisions in [the dependency check](logs/dependencies.tsv) were compared with the project lockfile. The adapted TR-06 sources are included in the source tree with their own [provenance](lean/NOTICE.md).

* The working tree compiled with `lake build`. The [compressed incremental log](logs/incremental-build.log.gz) includes repeated Lake warnings about upstream files outside the module system.
* A separate temporary source tree started without project build products. It reused the pinned package checkouts and their caches. During the [first pass](logs/first-pass.log) one source was corrected in both trees. Lake detected the edit to SmallOrders.lean and requested a rerun. The complete Lean source trees and audit file were compared and `lake build` was rerun with the sources fixed. [The resumed build passed](logs/resume.log). The logs include style and deprecation warnings. Local machine paths in the first pass log are abbreviated.
* A second, separate temporary tree was then created from the final files by `sh tools/rebuild.sh .lake/packages`. This clean [single-pass build](logs/build.log) completed successfully with 18,395 Lake jobs. It reused only dependency checkouts and their build caches. The Lean sources, project configuration and manifest were compared with the working tree. No network-only reinstall of dependencies was tested.
* All three trees ran `lake env lean -j1 Audit.lean` successfully. The [outputs](logs/axioms.log) were byte-identical. All 1,935 declarations across 33 project modules passed Lean's axiom audit. The 119 individually printed public theorem statements include 116 depending on the three standard axioms and three depending on no axioms. No project-specific unproved axiom was used.
* The [graph](logs/constants.jsonl.gz) expands the types and bodies of all 119 printed theorem roots into 73,996 reachable constants. The [table](logs/closure.tsv) is computed from the graph. `python3 tools/check_records.py` independently traverses the saved graph and compares the counts and exact transitive axiom sets against Lean's output. This checks the consistency of records. It does not type check proof terms.

## Independent replay procedure

The bundled Lean4Lean executable could not read the project's compiled module format. The build script takes a clean [upstream Lean4Lean checkout](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436), works in a temporary copy, uses the project's Lean and Batteries, and adapts the import loader to Lean 4.37's constant map. It also updates the reference to the decrease proof for Nat.bitwise. The primitive self-tests remain active. The type checker and the loop replaying declarations are unchanged.

Run from the built project. The final line of the checker build log supplies the executable path.

```sh
git clone https://github.com/digama0/lean4lean.git /tmp/TR05-lean4lean-src
git -C /tmp/TR05-lean4lean-src checkout d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
python3 tools/build_checker.py /tmp/TR05-lean4lean-src > /tmp/TR05-checker-build.log
export TR05_LEAN4LEAN="$(tail -1 /tmp/TR05-checker-build.log)"
LEAN_NUM_THREADS=1 lake env python3 tools/kernel.py >logs/lean4lean.log 2>&1
python3 tools/check_records.py
```

This replay uses the module imports as a starting environment. It does not independently replay Lean, Mathlib, TauCeti or other external packages. The checker is a second implementation of kernel checking running on Lean's compiled declarations. It shares the Lean runtime and loader. Neither this replay nor the ordinary build checks the parts of the manuscript outside the formal development.

### Replay outcome

[Lean4Lean's log](logs/lean4lean.log) reports success for all 33 local modules. Recreate the [constant inventory](logs/inventory.tsv) using `lake env lean -j1 Inventory.lean >logs/inventory.tsv`. The [record check](logs/records.log) compares the number of occurrences of each name and kind in the inventory against all additions recorded by the checker. In particular the generated ManifoldDimension.eq_1 occurs in three modules and is counted three times.

| Inventory entries | Treatment |
| ---: | --- |
| 1,430 theorem declarations, 479 definitions and 8 inductive declarations | The 1,917 explicit additions in Lean4Lean's report |
| 8 constructors and 8 recursors | Lean4Lean regenerates these from the inductive declarations and compares them with the originals |
| 2 partial declarations | Lean4Lean skips these compiler-generated execution helpers for parity and jet. Neither is reachable in the transitive proof graph of the 119 printed theorem roots. |

All 1,935 entries are covered by Lean's separate axiom check. The comparison script also verifies the local source hashes in the replay report.
