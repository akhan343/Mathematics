module
public import SP03.JetFrameCubeSolve

/-! An arbitrary third-order shell perturbation and its first two coefficient rules. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open Jet

namespace Plan.Fixed
variable {w : Plan F}
theorem last (a : Plan.Fixed w) : FixedM w.last := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact (FixedB.k.mul a.O.tr).mul a.Z
  · exact FixedB.k.mul a.O.tr
  · exact FixedB.k


end Plan.Fixed

namespace Plan.DiffAt
variable {p t : Plan ℂ} {w : Plan F}
theorem middle (a : Plan.DiffAt p w t) : DiffM p.middle w.middle (p.dmiddle t) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact a.Z
  · exact Diff.one
  · exact Diff.zero
  · exact a.O
  · exact (a.S.mul a.Z).sub_one
  · exact a.S
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero


theorem quadratic (a : Plan.DiffAt p w t) : DiffM p.quadratic w.quadratic (p.dquad t) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact ((a.O.tr.mul ((a.Z.mul a.U.tr).add a.B₀.tr)).add a.C.tr).pre_k
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero


end Plan.DiffAt

def cubic (P T T₂ T₃ : M ℂ) := arc P T T₂ + parameter^3 • putM T₃

theorem cubic_shape {P T T₂ T₃ : M ℂ} (s : Shape P) (h : FreeBlocks T) (v : FreeBlocks T₂)
    (w : FreeBlocks T₃) : Shape (cubic P T T₂ T₃) := by
  constructor
  · intro i
    change arc P T T₂ i 0 + parameter^3 • putB (T₃ i 0) = _
    rw [(arc_shape s h v).col,w.col,map_zero,smul_zero,add_zero]
  intro i
  change arc P T T₂ 3 i + parameter^3 • putB (T₃ 3 i) = _
  rw [(arc_shape s h v).row,w.row,map_zero,smul_zero,add_zero]

theorem third_const (c : ℂ) : parameter^3 * DiagPole.cst c = HahnSeries.single (3:ℚ) c := by
  norm_num [parameter,DiagPole.cst,HahnSeries.C,pow_succ,HahnSeries.single_mul_single]

theorem cubic_diff (P T T₂ T₃ : M ℂ) : DiffM P (cubic P T T₂ T₃) T := by
  intro i j
  have x := arc_diff P T T₂ i j
  refine ⟨?_,x.fixed.add ((FixedB.put _).scale (by rw [map_pow,turn_s])),?_⟩
  · intro a b
    change OverCoeff (P i j a b) (arc P T T₂ i j a b + parameter^3 * DiagPole.cst (T₃ i j a b))
    rw [third_const]
    have q : OverCoeff 0 (HahnSeries.single (3:ℚ) (T₃ i j a b)) := by
      refine ⟨fun r u => ?_,by simp⟩
      exact HahnSeries.coeff_single_of_ne (by linarith)
    simpa only [add_zero] using (x.over a b).add q
  ext a b
  change (arc P T T₂ i j a b + parameter^3 * DiagPole.cst (T₃ i j a b)).coeff 1 = _
  rw [third_const,HahnSeries.coeff_add,x.coeff,HahnSeries.coeff_single_of_ne (by norm_num : (1:ℚ) ≠ 3),add_zero]

theorem cubic_twin (P T T₂ T₃ : M ℂ) : TwinM P (cubic P T T₂ T₃) (arc P T 0) T₂ := by
  intro i j
  refine ⟨⟨_,cubic_diff P T T₂ T₃ i j,arc_diff P T 0 i j⟩,?_⟩
  ext a b
  change (arc P T T₂ i j a b + parameter^3 * DiagPole.cst (T₃ i j a b) - arc P T 0 i j a b).coeff 2 = _
  rw [third_const,HahnSeries.coeff_sub,HahnSeries.coeff_add,HahnSeries.coeff_single_of_ne (by norm_num : (2:ℚ) ≠ 3),add_zero]
  change (swept P T i j a b + parameter^2 * DiagPole.cst (T₂ i j a b)).coeff 2 -
    (swept P T i j a b + parameter^2 * DiagPole.cst 0).coeff 2 = _
  norm_num [sq,parameter,DiagPole.cst,HahnSeries.C,HahnSeries.single_mul_single]

theorem gap_three {x : F} (t : turn x = x) {r : ℚ} (u : 2 < r) (v : r < 3) :
    x.coeff r = 0 := by
  by_contra ne
  have w := turn_coeff x r
  rw [t] at w
  obtain ⟨n,rfl⟩ := (phase_one_iff r).mp (mul_right_cancel₀ ne (w.symm.trans (one_mul _).symm))
  norm_cast at u v
  omega

theorem read_three {A V T : B ℂ} {X Y : B F} (x : Diff A X V) (y : Twin A X Y T)
    (i j : Fin 2) (r : ℚ) (u : r < 3) :
    (X i j - (HahnSeries.single 0 (A i j) + HahnSeries.single 1 (V i j) +
      HahnSeries.single 2 (T i j + (Y i j).coeff 2))).coeff r = 0 := by
  rcases lt_trichotomy r 2 with z|z|z
  · rw [← sub_sub,HahnSeries.coeff_sub,x.gap i j r z,HahnSeries.coeff_single_of_ne z.ne,sub_zero]
  · subst r
    have h := y.coeff i j
    rw [HahnSeries.coeff_sub] at h
    simp [← h]
  simp [gap_three (x.fixed_entry i j) z u,z.ne',show r ≠ 0 by linarith,show r ≠ 1 by linarith]

end SP03.Series.JetFrame
end
