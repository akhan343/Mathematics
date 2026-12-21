module
public import SP03.DiagPoleRank
public import SP03.ConeStep

/-! The pole is simple. Its normalized principal part can also be imposed on a deformation with independent entries. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

namespace Plan
variable {K : Type} [Field K]

def last (x : Plan K) : Bl K :=
  !![0,0,0,0;0,0,0,0;0,0,0,0;0,x.z*x.o,x.o,1]

def trail (x y : Plan K) : M K := fromBlocks 0 (-y.last) x.last 0

theorem scaled_travel (x : Plan K) {t : K} (n : t ≠ 0) :
    t • x.travel t = unit11 + t^2 • x.last := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [travel,unit11,last,n,sq,mul_assoc]

theorem scaled_Y (x y : Plan K) {t : K} (n : t ≠ 0) :
    t • x.Y y t = lead K + t • double x.fixed y.fixed + t^2 • x.trail y := by
  simp only [Y,lead,trail,double,fromBlocks_smul,fromBlocks_add,smul_neg,smul_zero,
    neg_add,add_zero,zero_add,scaled_travel _ n]

theorem put_fixed (x : Plan ℂ) : put4 x.fixed = x.lift.fixed := by
  ext i k : 1
  unfold put4 lift
  generalize cst = φ
  fin_cases i <;> fin_cases k <;> simp [fixed]
theorem put_last (x : Plan ℂ) : put4 x.last = x.lift.last := by
  ext i k : 1
  unfold put4 lift
  generalize cst = φ
  fin_cases i <;> fin_cases k <;> simp [last]
theorem put_unit11 : put4 unit11 = unit11 := by
  ext i k : 1
  fin_cases i <;> fin_cases k <;> simp [unit11,put4]
theorem put_off (A B : Bl ℂ) :
    put (fromBlocks 0 (-A) B 0) = fromBlocks 0 (-(put4 A)) (put4 B) 0 := by
  change (fromBlocks 0 (-A) B 0).map cst=_
  rw [fromBlocks_map, Matrix.map_zero cst (map_zero cst),← map_neg]
  rfl

theorem scaled_over (x y : Plan ℂ) : over (lead ℂ) (scale (x.lift.Y y.lift parameter)) := by
  have h := over_quad (lead ℂ) (double x.fixed y.fixed) (x.trail y)
  rw [scale,scaled_Y _ _ nonzero]
  simp only [lead,trail,put_off,put_unit11,put_dbl,put_fixed,put_last] at h
  exact h
end Plan

theorem exact_lead (L R : M ℂ) (x y : Plan ℂ) :
    let X := put L * x.lift.Y y.lift parameter * (put R)ᵀ
    low (-1) X ∧ part (-1) X = L * lead ℂ * Rᵀ := by
  intro X
  have v : over (L * lead ℂ * Rᵀ) (scale X) := by
    have z {K : Type} [Field K] (A B C : M K) (t : K) :
        t • (A * B * C) = A * (t • B) * C := by rw [Matrix.mul_smul,Matrix.smul_mul]
    unfold X scale
    rw [z]
    obtain ⟨a,b⟩ := x.scaled_over y
    change over _ (datum L * scale (x.lift.Y y.lift parameter) * (datum R)ᵀ)
    exact ⟨((datum_low _).right a).right (datum_low _).tr, by
      rw [right_part ((datum_low _).right a) (datum_low _).tr, left_part (datum_low _) a,
        part_transpose,part_data,part_data,b]⟩
  have l : low (-1) X := low_iff.mpr fun r h => by
    rw [← part_shift]; exact low_iff.mp v.1 _ (by linarith)
  refine ⟨l,?_⟩
  have b := part_shift X (-1)
  rw [neg_add_cancel,v.2] at b
  exact b.symm

end SP03.Series.DiagPole
end
