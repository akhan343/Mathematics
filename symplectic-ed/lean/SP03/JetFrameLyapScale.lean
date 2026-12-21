module
public import SP03.JetFrameLyapTurn

/-! The exact Laurent solution and the data jet with a variable nonzero rate coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

open DiagPole

def rate (c : ℂ) : F := HahnSeries.single 1 c

theorem rate_ne {c : ℂ} (z : c ≠ 0) : rate c ≠ 0 := by
  intro t
  have q := congrArg (fun x : F => x.coeff 1) t
  simp [rate,z] at q

theorem rate_low {X : Mat 4 F} {p : ℚ} (c : ℂ) (h : low p X) :
    low (p+1) (rate c • X) := by
  intro i l r u
  change (HahnSeries.single (1:ℚ) c * X i l).coeff r=0
  rw [HahnSeries.coeff_single_mul,h i l _ (by linarith),mul_zero]

theorem rate_one (c : ℂ) (A : ComplexMat 4) : rate c • put A = mono 1 (c • A) := by
  ext i l : 1
  change HahnSeries.single (1:ℚ) c * HahnSeries.single 0 (A i l)=_
  rw [HahnSeries.single_mul_single,add_zero]
  rfl

theorem rate_inv {c : ℂ} (z : c ≠ 0) (A : ComplexMat 4) :
    (rate c)⁻¹ • put A = mono (-1) (c⁻¹ • A) := by
  rw [inv_smul_eq_iff₀ (rate_ne z)]
  symm
  ext i l : 1
  change HahnSeries.single (1:ℚ) c * HahnSeries.single (-1) (c⁻¹ * A i l) = _
  rw [HahnSeries.single_mul_single,add_neg_cancel,← mul_assoc,mul_inv_cancel₀ z,one_mul]
  rfl

theorem rate_sq {X : Mat 4 F} (c : ℂ) (a : low 0 X) : low 2 ((rate c)^2 • X) := by
  have r := rate_low c (rate_low c a)
  rw [zero_add,one_add_one_eq_two,smul_smul,← sq] at r
  exact r

theorem low_basis (L R : ComplexMat 4) {Y : JetFrame.M F} {p : ℚ}
    (a : low p (join Y)) : low p (basis (put L) (put R) Y) :=
  ((datum_low L).left a).right (datum_low Rᵀ)

theorem low_data (L R : ComplexMat 4) {Y : JetFrame.M F} {p : ℚ}
    (a : low p (join Y)) : low p (data (put L) (put R) Y) := by
  rw [data,← put_back]
  exact ((datum_low L).left a).right (datum_low (back R))

theorem polar (L R : ComplexMat 4) {p : JetFrame.Plan ℂ} {w : JetFrame.Plan F}
    {c : ℂ} (z : c ≠ 0) (a : JetFrame.Plan.Over p w) :
    low 0 (solution (put L) (put R) w (rate c) -
      mono (-1) (c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ))) := by
  have e : put (DiagPole.lead ℂ) = DiagPole.lead F := by
    rw [DiagPole.lead,DiagPole.Plan.put_off,DiagPole.Plan.put_unit11]
    rfl
  rw [solution_expansion,← e,← DiagPole.put_tr,← map_mul,← map_mul,rate_inv z,
    add_assoc,add_sub_cancel_left]
  exact (low_basis L R (over_join.mp a.middle).1).add
    ((rate_low c (low_basis L R (over_join.mp a.last).1)).mono (by norm_num))

end SP03.Series.JetFrame
end
