module
public import SP03.PackLinear

/-! Uniform integral representatives for the mixed factors. The geometric series has mass at most two at radius 1/512. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

set_option exponentiation.threshold 17000
open Polynomial
noncomputable section

theorem modulus_eq : modulus = base^26 := by
  rw [base,← pow_mul]
  rfl

theorem vanished : (base:RingM)^26 = 0 := by
  rw [← Nat.cast_pow,← modulus_eq,ZMod.natCast_self]

theorem red_dvd {p : ℤ[X]} (h : X^26 ∣ p) : red p = 0 := by
  obtain ⟨v,rfl⟩ := h
  rw [map_mul,map_pow,red_X,vanished,zero_mul]

def jet (w : ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => 1 + -(X * C w * jet w n)

theorem jet_bound {w : ℤ} (h : w.natAbs ≤ 256) (n : ℕ) :
    mass (jet w n) ≤ 2 := by
  induction n with
  | zero => simp [mass,wt,jet]
  | succ n ih =>
    rw [jet]
    refine (mass_add _ _).trans ?_
    rw [mass_one,mass_neg]
    have a : mass (X*C w) ≤ 1/2 := by
      rw [mass_linear,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      have l : (w.natAbs:ℚ) ≤ 256 := by exact_mod_cast h
      linarith
    have b := (mass_mul (X*C w) (jet w n)).trans (mul_le_mul a ih (mass_nonneg _) (by norm_num))
    linarith

theorem jet_div (w : ℤ) (n : ℕ) :
    X^n ∣ 1 - jet w n * (1+X*C w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jet,pow_succ]
    convert mul_dvd_mul ih (dvd_mul_right X (-C w)) using 1
    ring

theorem geometric (x : RingM) :
    (1+x)*(1+x^2)*(1+x^4)*(1+x^8)*(1+x^16)*(1-x) = 1-x^32 := by ring

theorem geom_spec (w : ℤ) : (geom w:RingM)*(1+base*(w:RingM))=1 := by
  let x : RingM := -((base:RingM)*w)
  have e : x^32=0 := by
    have u : x^26 = 0 := by
      rw [show x = -((base:RingM)*w) from rfl,neg_pow,mul_pow,vanished,zero_mul,mul_zero]
    rw [show 32=26+6 by decide,pow_add,u,zero_mul]
  have g := geometric x
  rw [e,sub_zero] at g
  rw [geom]
  simp only [cast_cut,Nat.cast_mul,Nat.cast_add,Nat.cast_one,cast_opp,cast_lin]
  dsimp [x] at g
  rw [sub_neg_eq_add] at g
  convert g using 1
  ring

theorem inverse_series (w : ℤ) : Rep (Form.invSeries w) (invSeries w) := by
  rw [Form.invSeries,invSeries]
  by_cases h : w.natAbs ≤ 256
  · rw [dite_eq_left h,ite_eq_left h]
    refine ⟨Nat.one_pos,jet w 26,?_,?_,?_⟩
    · simpa using jet_bound h 26
    · have e := red_dvd (jet_div w 26)
      rw [map_sub,map_mul,map_add,map_one,map_mul,red_X,red_C,sub_eq_zero] at e
      change red (jet w 26) = (geom w:RingM)
      calc
        _ = red (jet w 26)*((1+base*(w:RingM))*(geom w:RingM)) := by
          rw [mul_comm _ (geom w:RingM),geom_spec,mul_one]
        _ = _ := by rw [← mul_assoc,← e,one_mul]
    · change X^26 ∣ C ((1:ℕ):ℤ)*1-jet w 26*(1+X*C w)
      simpa only [Nat.cast_one,map_one,mul_one] using jet_div w 26
  · rw [dite_eq_right h,ite_eq_right h]
    exact rep_const _

theorem gap_ok (i j : Level) : Rep (Form.gap i j) (gap i j) := by
  unfold Form.gap gap
  split
  · split <;> exact inverse_const _
  · split
    · exact (time.mul (inverse_series _)).trim
    · exact (time.mul (inverse_series _)).minus

end
end SP03.Merge.Pack
