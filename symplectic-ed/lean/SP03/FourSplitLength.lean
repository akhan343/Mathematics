module
public import SP03.FourSplitSector

/-! Eightfold reduction of the length of any finite independent diagonal fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module Series.Gauge.Plane.Pole

theorem signed_trace (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    LinearMap.trace ℂ (A d) (fourier d) + 6976 = (finrank ℂ (A d) : ℂ) := by
  let := finite_length f
  have p (g : Masks) (b : Label) (r : SameCut g b) {k : ℕ}
      (h : count d (locus b)=k ∧ ∀ Y : Fiber d, locus b Y.val → Good d Y.val) :
      LinearMap.trace ℂ (A d) (rep d g) = chi g * (k:ℂ) := by
    rw [rep,map_smul,smul_eq_mul,fixed_trace f r h]
  rw [fourier,map_sum,sum_masks,rep_zero,LinearMap.trace_one,
    p (1,1,1) (solo 0) (by decide +kernel) (singleton v 0),
    p (1,0,0) (solo 1) (by decide +kernel) (singleton v 1),
    p (0,1,0) (solo 2) (by decide +kernel) (singleton v 2),
    p (0,0,1) (solo 3) (by decide +kernel) (singleton v 3),
    p (0,1,1) (two 0) (by decide +kernel) (halves v 0),
    p (1,0,1) (two 1) (by decide +kernel) (halves v 1),
    p (1,1,0) (two 2) (by decide +kernel) (halves v 2)]
  simp only [chi,Census.sign,zero_add,add_zero,show (1:ZMod 2)+1=0 by decide,
    ite_true,one_ne_zero,ite_false]
  norm_num
  ring

theorem length_formula (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (A d) = 6976 + 8 * finrank ℂ (sector d) := by
  let := finite_length f
  have t := signed_trace v f
  rw [TauCeti.LinearMap.trace_eq_mul_finrank_range (square d),add_comm] at t
  unfold sector
  exact_mod_cast t.symm

end SP03.Triple.FourSplit
end
