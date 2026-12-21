module
public import SP03.FlowTreeChains
public import SP03.MergeGraph

/-! Evaluation of the actual polynomial fractions used by the merge traversal. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

namespace Packed
open Polynomial Merge
variable (φ : ℤ[X] →+* K) (u : Function.Injective φ)

/-- A symbolic specialization. Injectivity rules out poles at every packed denominator. -/
def evalForm (f : Form) := φ f.a / φ f.b

def weight (w : ℤ) := φ X * (w : K)

def level (i : Level) := if i.right then -1-weight φ i.h else weight φ i.h

@[simp] theorem int (w : ℤ) : φ (C w) = (w : K) := map_intCast (φ.comp C) w

@[simp] theorem one : evalForm φ 1 = 1 := by
  change φ (C ((1:ℕ) : ℤ)) / φ 1=1
  simp

@[simp] theorem zero : evalForm φ 0 = 0 := by
  change φ (C ((0:ℕ) : ℤ)) / φ 1=0
  simp

@[simp] theorem trim (f : Form) : evalForm φ f.trim=evalForm φ f := rfl

@[simp] theorem mul (f g : Form) :
    evalForm φ (f*g)=evalForm φ f * evalForm φ g := by
  change φ (f.a*g.a) / φ (f.b*g.b) = _
  rw [map_mul,map_mul,← div_mul_div_comm]
  rfl

@[simp] theorem minus (f : Form) : evalForm φ f.minus= -evalForm φ f := by
  change φ (-f.a) / φ f.b = _
  rw [map_neg,neg_div]
  rfl

include u in
theorem denominator (f : Form) : φ f.b ≠ 0 := by
  have : NeZero md := ⟨by decide⟩
  have : Nontrivial (ZMod md) := ZMod.nontrivial_iff.mpr (by decide)
  intro z
  have t : f.b=0 := u (z.trans (map_zero φ).symm)
  exact f.unit.ne_zero (by rw [t,map_zero])

include u in
theorem add (f g : Form) :
    evalForm φ (f+g) = evalForm φ f + evalForm φ g := by
  change φ (f.a*g.b+f.b*g.a) / φ (f.b*g.b) = _
  rw [evalForm,evalForm,map_add,map_mul,map_mul,map_mul,
      div_add_div _ _ (denominator φ u f) (denominator φ u g)]

@[simp] theorem param : evalForm φ Form.t = φ X := by
  change φ X / φ 1=_
  simp

@[simp] theorem positive (w : ℤ) : evalForm φ (Form.pos w) = weight φ w := by
  change φ (X*C w) / φ 1=_
  simp [weight]

theorem guard {w : ℤ} (h : w.natAbs ≤ 256) : signed w + 1 ≤ md := by
  rw [signed]
  split
  next e =>
    have p : 0 < w.natAbs * radix := Nat.mul_pos (by omega) (by decide)
    have q : w.natAbs * radix < md := lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide)
    rw [Nat.mod_eq_of_lt q]
    omega
  exact Nat.mod_lt _ (by decide)

theorem negative {w : ℤ} (h : w.natAbs ≤ 256) :
    evalForm φ (Form.neg w) = -(1+weight φ w) := by
  rw [Form.neg,dite_eq_left (guard h)]
  simp [evalForm,weight]

theorem small {w : ℤ} (h : w.natAbs ≤ 256) (e : w ≠ 0) :
    evalForm φ (Form.invSmall w) = (w:K)⁻¹ := by
  simp [evalForm,(Form.sc_ok h e).1,(Form.sc_ok h e).2]

theorem series {w : ℤ} (h : w.natAbs ≤ 256) :
    evalForm φ (Form.invSeries w) = (1+weight φ w)⁻¹ := by
  simp [evalForm,(Form.series_ok h).1,(Form.series_ok h).2,weight]

include u in
theorem nz {w : ℤ} (h : w.natAbs ≤ 256) : 1+weight φ w ≠ 0 := by
  have a := denominator φ u (Form.invSeries w)
  simpa only [(Form.series_ok h).2,map_add,map_one,map_mul,int,weight] using a

include u in
theorem gap (i j : Level) (h : i.h.natAbs ≤ 128) (k : j.h.natAbs ≤ 128)
    (d : i.right=j.right → i.h ≠ j.h) :
    evalForm φ (Form.gap i j) = φ X * (level φ j - level φ i)⁻¹ := by
  have f : φ X ≠ 0 := fun e => X_ne_zero (u (e.trans (map_zero φ).symm))
  have a : (i.h + j.h).natAbs ≤ 256 := by omega
  have b : (i.h - j.h).natAbs ≤ 256 := by omega
  have c : (j.h - i.h).natAbs ≤ 256 := by omega
  have z : weight φ i.h + weight φ j.h = weight φ (i.h+j.h) := by simp [weight,mul_add]
  rw [Form.gap]
  by_cases e : i.right=j.right
  · simp only [beq_iff_eq.mpr e,↓reduceIte]
    cases m : i.right <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rw [small φ c (sub_ne_zero.mpr (d e).symm)]
      have r : level φ j - level φ i = φ X * ((j.h-i.h:ℤ):K) := by
        simp [level,m,← e,weight,mul_sub]
      rw [r,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ f,mul_one]
    rw [small φ b (sub_ne_zero.mpr (d e))]
    have r : level φ j - level φ i = φ X * ((i.h-j.h:ℤ):K) := by
      simp [level,m,← e,weight,mul_sub]
    rw [r,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ f,mul_one]
  have n : (i.right == j.right) = false := by simp [e]
  simp only [n,Bool.false_eq_true,↓reduceIte]
  cases m : i.right
  · have r : j.right=true := by cases a : j.right <;> first | rfl | exact (e (m.trans a.symm)).elim
    have t : level φ j-level φ i= -(1+weight φ (i.h+j.h)) := by
      simp [level,m,r,← z]
      ring
    rw [t,inv_neg,mul_neg]
    simp [series φ a]
  have r : j.right=false := by cases a : j.right <;> first | rfl | exact (e (m.trans a.symm)).elim
  have t : level φ j-level φ i= 1+weight φ (i.h+j.h) := by
    simp [level,m,r,← z]
    ring
  simp [t,series φ a]

end Packed

end SP03.CaseFlow
end
