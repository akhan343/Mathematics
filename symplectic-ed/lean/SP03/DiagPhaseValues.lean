module
public import SP03.DiagPhaseAngles

/-! The additional trace direction and square-root fibers on the conic. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

namespace Data
variable {D : Data ℂ}

def exceptional (D : Data ℂ) := -D.m.1 / D.m.2
def locus (D : Data ℂ) : Bool ⊕ Unit → ℂ := Sum.elim D.angle (fun _ => D.exceptional)

theorem clear {H : Quad ℂ} {f : Form ℂ} (h : avoid H f ≠ 0) :
    f.1 ≠ 0 ∧ f.2 ≠ 0 ∧ f.1-f.2 ≠ 0 := by
  simp only [avoid,ne_eq,mul_eq_zero,not_or] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

theorem trace_zero (h : good D ≠ 0) : D.m.1 + D.exceptional*D.m.2=0 := by
  rw [exceptional,div_mul_cancel₀ _ (clear (check h).2.2.2.2.2.2).2.1,add_neg_cancel]

theorem excl (h : good D ≠ 0) : D.p D.exceptional ≠ 0 :=
  fun z => (regular h z).2.2 (trace_zero h)

theorem locus_inj (h : good D ≠ 0) : Function.Injective D.locus := by
  rintro (b|⟨⟩) (c|⟨⟩) y
  · exact congrArg Sum.inl (inj h y)
  · exact (excl h ((congrArg D.p y).symm.trans (at_root h _))).elim
  · exact (excl h ((congrArg D.p y).trans (at_root h _))).elim
  rfl

theorem nonbranch (h : good D ≠ 0) (i : Bool ⊕ Unit) :
    D.locus i ≠ 0 ∧ -1-D.locus i ≠ 0 := by
  cases i with
  | inl i => exact away h (at_root h i)
  | inr i =>
    obtain ⟨a,b,c⟩ := clear (check h).2.2.2.2.2.2
    change D.exceptional ≠ 0 ∧ -1-D.exceptional ≠ 0
    have e := trace_zero h
    constructor
    · intro z; exact a (by simpa [z] using e)
    intro z
    rw [← sub_eq_zero.mp z] at e
    apply c
    linear_combination e

end Data

def sqrtC (x : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq x (n:=2) (by decide)).choose
theorem sqC (x : ℂ) : sqrtC x ^ 2 = x :=
  (IsAlgClosed.exists_pow_nat_eq x (n:=2) (by decide)).choose_spec

def choice (x : ℂ) (s : Bool) := signBit s * sqrtC x

theorem choice_sq (x : ℂ) (s : Bool) : (choice x s)^2=x := by
  rw [choice,mul_pow,sq_sign,sqC,one_mul]

theorem choice_nz {x : ℂ} (h : x ≠ 0) (s : Bool) : choice x s ≠ 0 := by
  intro z
  exact h (by rw [← choice_sq x s,z]; norm_num)

theorem choice_inj {x : ℂ} (h : x ≠ 0) : Function.Injective (choice x) := by
  intro i j t
  have z : sqrtC x ≠ 0 := fun k => h (by rw [← sqC x,k]; norm_num)
  exact signBit_inj (mul_right_cancel₀ z t)

end SP03.Series.DiagPhase
end
