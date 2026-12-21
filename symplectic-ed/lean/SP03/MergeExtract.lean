module
public import SP03.MergeFunction
public import Mathlib.Data.Int.ModEq

/-! One composite radix suffices. Extracting a leading coefficient is legitimate after clearing every unit denominator. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
open Polynomial

/-- A specification over integer polynomials, independent of reduction. -/
def Leading (f : Form) (k : ℕ) (b : ℤ) :=
  X^(k+1) ∣ f.a - C b * X^k * f.b

theorem form_integrality (f : Form) :
    IsUnit (ev f.b) ∧ ev f.a = (f.n:R)*ev f.b := ⟨f.unit,f.realizes⟩

theorem form_reduce {f : Form} {k : ℕ} {b : ℤ}
    (h : Leading f k b) (size : k+1 ≤ 26) :
    (f.n:ℤ) ≡ b*(radix:ℤ)^k [ZMOD (radix:ℤ)^(k+1)] := by
  obtain ⟨u,e⟩ := h
  have t := congrArg ev e
  rw [map_sub,map_mul,map_mul,map_pow,ev_C,ev_X,map_mul,map_pow,ev_X,f.realizes] at t
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp f.unit
  have r := congrArg (· * w) t
  simp only [mul_assoc,sub_mul,hw,mul_one] at r
  let : NeZero md := ⟨by decide⟩
  let c : ℤ := ↑(ev u*w).val
  have u₁ : (c:R) = ev u*w := by simp [c]
  have r₁ : ((f.n:ℤ):R) =
      ((b*(radix:ℤ)^k + (radix:ℤ)^(k+1)*c : ℤ):R) := by
    push_cast
    rw [u₁,add_comm]
    exact sub_eq_iff_eq_add.mp r
  have r₂ := (ZMod.intCast_eq_intCast_iff _ _ _).mp r₁
  have d : (radix:ℤ)^(k+1) ∣ (md:ℤ) := by
    rw [md,Nat.cast_pow]; exact pow_dvd_pow _ size
  exact (r₂.of_dvd d).trans (Int.modEq_iff_add_fac.mpr ⟨c,rfl⟩).symm

theorem clean_eq {r : ℕ} (h : clean r) :
    output r=digit r*radix^exponent r := by
  have a := Nat.mod_add_div (output r) (radix^exponent r)
  rw [show output r % radix ^ exponent r = 0 from h,zero_add,mul_comm] at a
  exact a.symm

theorem extract {r : ℕ} {b : ℤ} (h : Leading (Form.function r) (exponent r) b)
    (size : exponent r+1 ≤ 26) (c : clean r) :
    b ≡ (digit r : ℤ) [ZMOD (radix:ℤ)] := by
  have a := form_reduce h size
  rw [Form.function_n] at a
  have v : (total r:ℤ) ≡ (digit r:ℤ)*(radix:ℤ)^exponent r [ZMOD (radix:ℤ)^(exponent r+1)] := by
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,Int.natCast_modEq_iff,← clean_eq c]
    exact (Nat.mod_mod _ _).symm
  have j := a.symm.trans v
  rw [pow_succ'] at j
  exact Int.ModEq.mul_right_cancel' (pow_ne_zero _ (by decide : (radix:ℤ)≠0)) j

end

end SP03.Merge
