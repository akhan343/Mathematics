module
public import SP03.SliceCount
public import SP03.SignedSelection
public import SP03.PartialBlocks

/-! A scalar cell of the rank-two normalized operator at diagonal data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

abbrev V (R : Type) := Fin 4 → R
def Cell (a b : R) (p v : V R) : Prop :=
  p 0 * v 0 - p 2 * v 1 = a * v 2 ∧
  p 1 * v 1 - p 2 * v 0 = b * v 3 ∧
  v 2 - p 3 * v 3 = a * v 0 ∧
  v 3 - p 3 * v 2 = b * v 1

def F (a b : R) (p : V R) :=
  a^2*b^2 - b^2*p 0 - a^2*p 1 - 2*a*b*p 2*p 3 + (p 0*p 1 - (p 2)^2)*(1-(p 3)^2)

def row (v : V R) : V R := ![v 0^2,v 1^2,v 0*v 1,v 2*v 3]
def Forms (v : Idx m → V R) := ∑ i, row (v i)
def goal (R : Type) [CommRing R] : V R := ![1,1,0,0]

variable {a b : R} {p v : V R}

theorem Cell.scale (h : Cell a b p v) (c : R) : Cell a b p (c • v) := by
  obtain ⟨l,k,g,e⟩ := h
  simp only [Cell,Pi.smul_apply,smul_eq_mul]
  exact ⟨by linear_combination c*l,by linear_combination c*k,
    by linear_combination c*g,by linear_combination c*e⟩

theorem row_scale (v : V R) (c : R) : row (c • v)=c^2 • row v := by
  funext i
  fin_cases i <;> simp [row] <;> ring

theorem Cell.first (h : Cell a b p v) :
    (p 2*b + p 3*a*p 1)*v 1=(p 0*b+p 3*a*p 2-a^2*b)*v 0 := by
  obtain ⟨l,k,g,_⟩ := h
  linear_combination -b*l+p 3*a*k-a*b*g

theorem Cell.determinant (h : Cell a b p v) : F a b p*v 0 = 0 := by
  obtain ⟨l,k,g,e⟩ := h
  unfold F
  linear_combination (p 1*(1-p 3^2)-b^2)*l + (p 2*(1-p 3^2)+a*b*p 3)*k +
    (a*p 1-a*b^2+b*p 2*p 3)*g + (a*p 1*p 3+b*p 2)*e

theorem Cell.zero (h : Cell a b p v) (z : IsUnit (F a b p)) : v=0 := by
  obtain ⟨l,k,g,e⟩ := h
  funext i
  rw [Pi.zero_apply]
  apply z.mul_left_cancel
  rw [mul_zero]
  fin_cases i
  · exact Cell.determinant ⟨l,k,g,e⟩
  · change F a b p * v 1=0
    unfold F
    linear_combination (p 2*(1-p 3^2)+a*b*p 3)*l+(p 0*(1-p 3^2)-a^2)*k+
      (b*p 0*p 3+a*p 2)*g+(b*p 0-b*a^2+a*p 2*p 3)*e
  · change F a b p * v 2=0
    unfold F
    linear_combination (a*p 1-a*b^2+b*p 2*p 3)*l + (a*p 2+b*p 0*p 3)*k +
      (p 0*p 1-p 2^2-b^2*p 0)*g + (p 0*p 1*p 3 + a*b*p 2 - p 2^2*p 3)*e
  · change F a b p * v 3=0
    unfold F
    linear_combination (b*p 2+a*p 1*p 3)*l + (b*p 0-b*a^2+a*p 2*p 3)*k +
      (p 0*p 1*p 3+a*b*p 2-p 2^2*p 3)*g + (p 0*p 1-p 2^2-a^2*p 1)*e

theorem Cell.unique (h : Cell a b p v) {w : V R} (u : Cell a b p w)
    (i : IsUnit a) (j : IsUnit b) (k : IsUnit (p 2*b + p 3*a*p 1))
    (e : v 0=w 0) : v=w := by
  have y := k.mul_left_cancel (h.first.trans (by rw [e]; exact u.first.symm))
  have z := i.mul_left_cancel (h.1.symm.trans (by rw [e,y]; exact u.1))
  have t := j.mul_left_cancel (h.2.1.symm.trans (by rw [e,y]; exact u.2.1))
  funext l
  fin_cases l <;> assumption

end SP03.Series.Gauge.Slice.Four
end
