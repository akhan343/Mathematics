import RA17

/-! Audit the transitive axiom dependencies of every declaration in the
project, including private helpers and compiler-generated declarations.

This is a separate driver and is not imported by the mathematical proof.
The command writes one row per declaration. It fails on any axiom outside
the whitelist, on missing constants, and on project axiom declarations.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut axioms : NameSet := {}
  let f ← IO.FS.Handle.mk "logs/declarations.tsv" .write
  f.putStrLn "module\tdeclaration\ttransitive axioms"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RA17).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        let some info := env.find? name | throwError "Missing declaration {mod}, {name}"
        if let .axiomInfo _ := info then throwError "Project axiom {name}"
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice,`propext,`Quot.sound].contains a) do
          throwError "Unexpected axiom dependencies of {mod}, {name}: {axs}"
        for a in axs do axioms := axioms.insert a
        f.putStrLn s!"{mod}\t{name}\t{axs}"
        declarations := declarations + 1
  f.flush
  logInfo m!"Checked {declarations} declarations in {modules} project modules."
  logInfo m!"Transitive union {axioms.toArray}"

