module

public import MF31.PairPeel
public import Mathlib.LinearAlgebra.Matrix.Rank
import all MF31.GenBlock
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! Multiplicity of a real scalar and the number of unstable eigenvalues. -/
@[expose] public section

namespace MF31
open Matrix Polynomial Cube

/-- The geometric multiplicity of a real scalar bounds the number of places
that can be occupied by eigenvalues in the closed left half-plane. -/
theorem badCount_le_rank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A)
    (r : ℝ) : badCount A ≤ (A - r • 1).rank := by
  classical
  let p := (-A).charpoly.map (algebraMap ℝ ℂ)
  let w := algebraMap ℝ ℂ (-r)
  let R := A - r • 1
  have hp : p ≠ 0 := ((-A).charpoly_monic.map _).ne_zero
  have hm := LinearMap.finrank_eigenspace_le (Matrix.toLin' (-A)) (-r)
  have he : Module.End.eigenspace (Matrix.toLin' (-A)) (-r) = R.mulVecLin.ker := by
    rw [Module.End.eigenspace_def]
    have eq : Matrix.toLin' (-A) - (-r) • 1 = -R.mulVecLin := by
      rw [← Matrix.toLin'_apply', show R = A - r • 1 from rfl,
        map_neg, map_sub, map_smul, Matrix.toLin'_one]
      change -Matrix.toLin' A - (-r) • LinearMap.id = _
      ext x i
      simp [sub_eq_add_neg, add_comm]
    rw [eq, LinearMap.ker_neg]
  rw [he, Matrix.charpoly_toLin'] at hm
  have hcount : Module.finrank ℝ R.mulVecLin.ker ≤ p.roots.count w := by
    rw [count_roots]
    exact hm.trans (le_rootMultiplicity_map hp (-r))
  have hsize : badCount A + p.roots.count w ≤ p.roots.card := by
    let bad (z : ℂ) := 0 ≤ z.re
    have hsub : p.roots.count w ≤ (p.roots.filter (fun z => ¬bad z)).card := by
      by_cases hw : w ∈ p.roots
      · have hn : ¬bad w := by
          intro hx
          have hz := (Polynomial.mem_roots hp).mp hw
          unfold p at hz
          rw [Polynomial.IsRoot, eval_map_algebraMap] at hz
          apply (Cube.Block.off_cut A h w hx hz).2
          simp [w]
        have eq : (p.roots.filter (fun z => ¬bad z)).count w = p.roots.count w := by
          rw [Multiset.count_filter, ite_eq_left hn]
        exact eq ▸ Multiset.count_le_card w _
      · simp [Multiset.count_eq_zero_of_notMem hw]
    have heq := congrArg Multiset.card (Multiset.filter_add_not bad p.roots)
    rw [Multiset.card_add] at heq
    exact (Nat.add_le_add_left hsub (badCount A)).trans_eq heq
  have hdeg : p.roots.card ≤ n := by
    refine (card_roots' p).trans ?_
    simp [p]
  have hr := R.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hr
  change badCount A ≤ R.rank
  omega

/-- Positive stability for real scalar-plus-rank-three P²-matrices. -/
theorem stability_rank_three {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A)
    (r : ℝ) (hr : (A - r • 1).rank ≤ 3) : Stable A := by
  have h₁ := (badCount_le_rank A h r).trans hr
  have h₂ := four_dvd_badCount A h
  exact stable_of_badCount_zero A (by omega)

end MF31

#print axioms MF31.badCount_le_rank
#print axioms MF31.stability_rank_three
