module
public import SP03.ThinBalance

/-! Recover both opposite entries from a single surviving forward entry. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


def lone (Y : ComplexMat m) (s t : Idx m) :=
  Y s t.swap=0 ∧ Y s.swap t=0 ∧ Y s.swap t.swap=0

def scale (d : Idx m → ℂ) (Y : ComplexMat m) (s t : Idx m) :=
  Y s t/(d s.swap*d t-d s*d t.swap)

theorem scaled (a : AlgebraicIndependent ℚ d) {s t : Idx m} (n : s≠t) :
    Y s t=(d s.swap*d t-d s*d t.swap)*scale d Y s t := by
  have w : d s.swap*d t-d s*d t.swap≠0 := by
    rw [mul_comm (d s.swap)]
    exact sub_ne_zero.mpr (ratio_ne a n).symm
  rw [scale,mul_div_cancel₀ _ w]

theorem opposite_pair (a : AlgebraicIndependent ℚ d) (g : Direction d Y) {s t : Idx m}
    (n : s≠t) (e : Y s.swap t.swap=0) :
    Y t s=(d s*d s.swap-d t*d t.swap)*scale d Y s t ∧
    Y t.swap s.swap=sign s*sign t*(d t^2-d s^2)*scale d Y s t := by
  have w : d s.swap*d t-d s*d t.swap≠0 := by
    rw [mul_comm (d s.swap)]
    exact sub_ne_zero.mpr (ratio_ne a n).symm
  have u := relation g.right s t
  have v := relation g.left s t
  simp only [transpose_apply,e,mul_zero,sub_zero,zero_sub] at u v
  refine ⟨?_,?_⟩
  · rw [scale,← mul_div_assoc,eq_div_iff w]
    have o : sign t≠0 := by cases t <;> simp [sign]
    apply mul_left_cancel₀ o
    linear_combination -d s.swap * u - d t.swap * v
  · rw [scale,← mul_div_assoc,eq_div_iff w]
    have o : sign s≠0 := by cases s <;> simp [sign]
    have f : sign s*sign s=1 := by cases s <;> simp [sign]
    apply mul_left_cancel₀ o
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,f,one_mul]
    linear_combination d s * u + d t * v

theorem opposite (a : AlgebraicIndependent ℚ d) (g : Direction d Y) {s t : Idx m}
    (n : s≠t) (e : lone Y s t) :
    Y t s=(d s*d s.swap-d t*d t.swap)*scale d Y s t ∧
    Y t.swap s.swap=sign s*sign t*(d t^2-d s^2)*scale d Y s t ∧
    Y t s.swap=0 ∧ Y t.swap s=0 := by
  have z : Y t s.swap=0 := by
    by_contra h
    have r := reverse_hit a g.right g.left h
    simp [e.1,e.2.1] at r
  have b : Y t.swap s=0 := by
    by_contra h
    have r := reverse_hit a g.right g.left h
    simp [e.1,e.2.1] at r
  have a' := opposite_pair a g n e.2.2
  exact ⟨a'.1,a'.2,z,b⟩

end SP03.Series.Gauge.Plane.Pole.Thin
