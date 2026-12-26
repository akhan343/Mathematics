module
public import SP03.SymRankClosure
public import SP03.SymRankFirst
public import SP03.SymRankLast
public import SP03.SymCompressFinal
public import SP03.SymCompressMarked

/-! Assemble the marked rank computation. The determinants are proved here.
The large row reductions in degrees through six are hypotheses. For transfer
to the independent family a further boundary certificate is required. -/
@[expose] public section
noncomputable section
namespace SP03.SymRank
open Matrix Module SymmetricCut SymmetricCut.Compressed
open PrimeFiber Series.Gauge.Plane.Pole.Compress
open _root_.SP03.SymmetricCut.Compressed.Pencil

set_option maxHeartbeats 2400000

instance prime : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
abbrev k := ZMod 1009
def sample : Label → k
  | .inl (.inl i) => ![1,5,12,70] i
  | .inl (.inr i) => ![23,68,83,37] i
  | .inr false => 7
  | .inr true => 11

theorem eight : (8 : k) ≠ 0 := by decide
theorem two : IsUnit (2 : k) := Residue.two_unit eight

variable (c : Chart (data sample))
abbrev U := Residue.sector c two 5
abbrev Inputs := ClosingRows (m:=211) (n:=9) (U c) (Marked.fixedVars c)
  (Marked.fixedVars c 0) (Marked.fixedVars c 1) First.table Last.table

theorem residue (gen : LinearMap.range (Residue.P sample two) ≤
    hull (Marked.fixedVars c) (U c))
    (base : finrank k (U c) ≤ 3423) (r : Inputs c) :
    Place.RankAtMost (data sample) 3652 := by
  obtain ⟨W,f,w,d⟩ := close_rows r First.nonzero Last.nonzero
  exact rank_at_most _ (Residue.P_cut two) W (gen.trans w) (d.trans (by omega))

theorem marked (sec : Marked.sectionOK c)
    (cub : ∀ a b d, (Marked.sign (Marked.moving a) ^^ Marked.sign (Marked.moving b) ^^
      Marked.sign (Marked.moving d)) = true →
      Marked.movingVars c a * Marked.movingVars c b * Marked.movingVars c d ∈
        step (Marked.fixedVars c) (F (Residue.read c) 2))
    (base : finrank k (U c) ≤ 3423) (r : Inputs c) : Place.RankAtMost (data sample) 3652 :=
  residue c (Marked.moving_test c two sec cub) base r

theorem transfer {ι : Type} {q : ι → PrimeFiber.Relation 4}
    (clear : Place.FamilyCuts sample q)
    (gen : LinearMap.range (Residue.P sample two) ≤ hull (Marked.fixedVars c) (U c))
    (base : finrank k (U c) ≤ 3423) (r : Inputs c) : GenericCount 4 31392 :=
  Place.one_prime eight clear (residue c gen base r)

#print axioms residue
#print axioms marked
#print axioms transfer
end SP03.SymRank
end
