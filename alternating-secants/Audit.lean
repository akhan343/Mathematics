import TR31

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
    if (`TR31).isPrefixOf mod then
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

#print axioms TR31.wedge_finrank
#print axioms TR31.plucker_coneSums
#print axioms TR31.secant_eq_closure
#print axioms TR31.secantDim_eq_trdeg
#print axioms TR31.trdeg_eq_rank
#print axioms TR31.secantDim_eq_secRank
#print axioms TR31.secantDim_isGreatest
#print axioms TR31.jacobianAt_pluckerSum
#print axioms TR31.zariskiTangent_wedge
#print axioms TR31.zariskiTangent_wedge_finrank
#print axioms TR31.secRank_le_expected
#print axioms TR31.secRank_concave
#print axioms TR31.secantDim_of_critical
#print axioms TR31.secantDim_eq_grid_max
#print axioms TR31.Integral.preserved
#print axioms TR31.Integral.existsUnique_first
#print axioms TR31.four_dimensions
#print axioms TR31.small_cubic
#print axioms TR31.small_quartic
#print axioms TR31.Word.word_sound
#print axioms TR31.Six.range
#print axioms TR31.Cubic.full
#print axioms TR31.Orbit.simultaneous
#print axioms TR31.Orbit.prefix
#print axioms TR31.Large.of_ratio
#print axioms TR31.Large.of_cutoff
#print axioms TR31.Large.from_seventeen
#print axioms TR31.Large.four
#print axioms TR31.Large.five
#print axioms TR31.Stationary.Exterior.independent
#print axioms TR31.Stationary.Exterior.filling
#print axioms TR31.Binary.sound
#print axioms TR31.Node.promote
#print axioms TR31.Forest.rules
#print axioms TR31.Forest.extra
#print axioms TR31.Forest.prove
#print axioms TR31.Pieces.all
#print axioms TR31.Cubic.all_residues
#print axioms TR31.Cubic.all
#print axioms TR31.Cubic.ordinary
#print axioms TR31.Direct.standard
#print axioms TR31.Bridge4.all
#print axioms TR31.Forest.Quartic.middle
#print axioms TR31.Opening4.all
#print axioms TR31.MiddleFive.all
#print axioms TR31.Large.four_all
#print axioms TR31.Large.five_all
#print axioms TR31.Layered.sound
#print axioms TR31.Layered.cover
#print axioms TR31.Forest.High.cover
#print axioms TR31.verified_pieces
#print axioms TR31.ordinary_quartic
#print axioms TR31.ordinary_quintic
#print axioms TR31.ordinary_high
#print axioms TR31.four_exception
#print axioms TR31.defective_iff
#print axioms TR31.rank_formula
#print axioms TR31.integral_certificate
