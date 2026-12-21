module
public import SP03.PackSound

/-! Exact encodings of scalar, monomial, linear, and constant-denominator factors. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

set_option exponentiation.threshold 17000
open Polynomial
noncomputable section

theorem time_power (k : ℕ) : Rep (Form.tpow k) (tpow k) := by
  refine ⟨by simp [tpow],X^k,?_,?_,?_⟩
  · simpa [tpow] using mass_X_pow k
  · simp [tpow]
  · simp [Form.tpow,tpow]

theorem time : Rep Form.t t := by
  refine ⟨by simp [t], X, ?_,?_,?_⟩
  · simpa [t] using mass_X_pow 1
  · simp [t]
  · simp [Form.t,t]

@[simp] theorem cast_lin (w : ℤ) : (lin w:RingM)=(base:RingM)*w := by
  unfold lin
  split
  next h =>
    have a : (w.natAbs:RingM) = -(w:RingM) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg h,Int.cast_neg]
    rw [cast_opp,Nat.cast_mul,a]; ring
  next h =>
    rw [Nat.cast_mul,← Int.cast_natCast w.natAbs,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]

theorem positional (w : ℤ) : Rep (Form.pos w) (pos w) := by
  refine ⟨by simp [pos],X*C w,?_,?_,?_⟩
  · rw [mass_linear,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    simp only [pos,Nat.cast_one,one_mul]
    split
    next h =>
      have e : (w.natAbs:ℚ) ≤ 512 := by exact_mod_cast h
      push_cast; linarith
    next => linarith [show (0:ℚ) ≤ w.natAbs by positivity]
  · rw [map_mul,red_X,red_C,pos,cast_lin]
  · simp [Form.pos,pos]

theorem negative (w : ℤ) : Rep (Form.neg w) (neg w) := by
  rw [Form.neg,neg]
  by_cases e : signed w+1≤md
  · rw [dite_eq_left e,ite_eq_left e]
    have h := ((rep_const 1).add (positional w)).minus
    obtain ⟨u,p,b,r,v⟩ := h
    refine ⟨u,p,b,r,?_⟩
    change X^26 ∣ _ * -(C ((1:ℕ):ℤ)*1+1*(X*C w)) - p*(1*1) at v
    simp only [Nat.cast_one,map_one,one_mul] at v
    exact v
  · rw [dite_eq_right e,ite_eq_right e]
    exact rep_const _

theorem inverse_const (w : ℤ) : Rep (Form.invSmall w) (invSmall w) := by
  rw [Form.invSmall,invSmall]
  by_cases h : w.natAbs ≤ 256 ∧ w ≠ 0
  · rw [dite_eq_left h,ite_eq_left h]
    refine ⟨Int.natAbs_pos.mpr h.2,C (if w<0 then (-1:ℤ) else 1),?_,?_,?_⟩
    · have hu : 1 ≤ w.natAbs := Int.natAbs_pos.mpr h.2
      rw [mass_C]
      split <;> simpa using (show (1:ℚ) ≤ w.natAbs by exact_mod_cast hu)
    · have u : (0:ℕ)<modulus := by decide
      rw [red_C]
      simp only
      split <;> simp [Nat.cast_sub u]
    · change X^26 ∣ C (w.natAbs:ℤ)*1 - C _*C w
      rw [Int.natCast_natAbs,← map_mul,mul_one]
      split
      next a => rw [abs_of_neg a,neg_one_mul,sub_self];exact dvd_zero _
      next a => rw [abs_of_nonneg (le_of_not_gt a),one_mul,sub_self];exact dvd_zero _
  · rw [dite_eq_right h,ite_eq_right h]
    exact rep_const _

end
end SP03.Merge.Pack
