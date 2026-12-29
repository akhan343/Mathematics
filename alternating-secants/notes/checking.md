# Replay of exported proof terms

December 29, 2026. The project uses Lean 4.37.0-rc1. See [package audit](../logs/packages.log) for exact revisions. The normal build, source audits and optional replay programs have different scopes.

## Verification layers

1. Lake invokes Lean on the mathematical project. The target definition lives in [Geometry.lean](../lean/TR31/Geometry.lean). The [audit driver](../Audit.lean) rejects project axioms and checks the dependencies of each project declaration. A [separate traversal](../Walk.lean) starts at `TR31.four_exception`, follows constants in types and bodies and records each visited name together with its module, declaration kind and number of direct dependencies. The accompanying adjacency table gives all direct edges, including self-edges from Lean’s constructor handling. Node zero is the main theorem. Run `python3 code/audit_dependencies.py` for an independent walk of the saved graph. Both use Lean's representation of expressions. The [statements driver](../Statements.lean) also tests the expanded conclusion.
2. The distribution's `leanchecker` replays the declarations of selected modules over their imports, using Lean's C++ kernel. It checks for inconsistencies between elaboration and replay. The [core transcript](../logs/leanchecker-core.log) and [final transcript](../logs/leanchecker-final.log) report the module names. Both runs succeeded. With the default flags the programs do not replay their imports from an empty environment.
3. [Nanoda](https://github.com/ammkrn/nanoda_lib) is a separate type checker implemented in Rust. We used version 0.4.31 and the [Lean export](https://github.com/leanprover/lean4export) JSONL format 3.1.0. Exporting selected **declarations**, including the proof terms of their transitive dependencies, avoids loading the entire environment into the second checker. Nanoda's [configuration](../code/nanoda.json) permits three named axioms. An unexpected axiom is a hard error. Nat and string extensions are enabled. The export program, its translation of Lean terms, and the implementation and machine remain part of this check's trust assumptions.
4. The [certificate reviewer](kernel-review.md) and [target reviewer](fidelity.md) inspected sources. A check of the conclusions against the question remains necessary even when all type checkers agree. The authors of these reviews were other AI agents in the same collaboration. No human referee approval is implied.

## Commands

After `lake build`, use the following from the project root. The two optional binaries must be present in the toolchain's `bin` directory. The script retains the raw exports in the ignored directory `build/recheck`. The ordinary Lean build and the self-contained Python and C++ arithmetic replays are independent of these optional binaries.

```sh
export LEAN_NUM_THREADS=1
lake env leanchecker -v TR31.Geometry TR31.Jacobian TR31.JacobianRank TR31.GeometryChart TR31.Propagation TR31.Exceptions TR31.Large TR31.Integral TR31.FirstMinor TR31.Assembly TR31.DegreeThree
lake env leanchecker -v TR31.Resolution TR31.Minors TR31.High.Join TR31.ChainRange TR31.Layered TR31.BinarySound TR31.Word TR31.ForestRules
./code/independent.sh geometry
./code/independent.sh rules
./code/independent.sh assembly
```

[The export driver](../code/independent.sh) lists every requested theorem. [The inventory check](../code/verify_export.py) requires each requested name to be represented by a theorem record with a type and a proof. It also records a hash of the local export. The indices and hashes can depend on the export order. The Nanoda checker inspects the actual declarations. Counts from different runs overlap.

* [Geometry](../logs/nanoda-geometry.log) checked 37,615 declarations. The [export inventory](../logs/export-geometry.log) includes the comparison of the two closures, Krull dimension and transcendence degree, generic and specialized Jacobian ranks, critical-rank propagation, concavity, the intrinsic affine tangent and its dimension.
* [Rules](../logs/nanoda-rules.log) checked 45,925 declarations. The [export inventory](../logs/export-rules.log) includes the binary verifier, the packed residue calculation, the finite tree rules and their interpretation, and the construction and selection of integral minors.
* [Assembly](../logs/nanoda-assembly.log) checked 46,963 declarations. This includes all four exceptional dimensions, the large-format sufficient condition, the degree-17 result, the two explicit tails for degrees four and five and the general implication from all the component theorems. The transcript includes the seven export records.

These are partial independent replays. In particular the implication `TR31.Pieces.all` takes a premise `Pieces`. The [closed proof](../lean/TR31/Resolution.lean) supplies that premise using the large computation files. No claim is made that Nanoda replayed the entire set of computational proofs or the closed classification.

## Standalone build and tables

The standalone source tree had its own Lake configuration and initially empty project build directory. It used a symlink to a shared cache of version-pinned external packages. The working tree received some modules after their standalone verification. The standalone tree received no working-tree project objects. Earlier jobs on two cubic modules were rescheduled after their source timestamps changed in a synchronization step.

The [clean build log](../logs/clean-build.log) is the final invocation of `lake build` after individual batches had compiled. Examples include [cubic batches](../logs/degree-three-clean.log), [finite strips](../logs/chain-range-clean.log), [quartic rows](../logs/rows-four-clean.log), [quartic assembly](../logs/middle-four-clean.log), [quintic and compact trees](../logs/forest-compact-clean.log), [direct cases](../logs/direct-clean-link.log), [large-degree cases](../logs/high-base-clean.log) and [the high-degree join](../logs/high-join-clean.log). The [binary audit](binary.md) includes per-module timings.

The [declaration list](../logs/declarations.tsv), [reachable constants](../logs/reachable.tsv) and [adjacency list](../logs/adjacency.tsv) matched byte for byte on both runs. Imports account for the difference between the count of project declarations and the reachable set. The root import file `TR31.lean` defines no constants. The 996 other project modules contribute declarations. Source inspection found no incomplete proof tactic or custom axiom. Three uses of the English verb “admit” occur inside documentation comments.

## Reproducibility notes

The bundled `lean4lean` executable identified itself internally with the 4.35.0 nightly of September 6. It [declined the 4.37 object header](../logs/lean4lean-geometry.log) before checking any terms. We used Nanoda with an explicit export instead. One early export command omitted the separate import `TR31.ChainLarge`. The exporter produced a partial file despite reporting missing names. The current driver imports that module explicitly and checks target presence before invoking the type checker. Compilation of the project is independent of this command.
