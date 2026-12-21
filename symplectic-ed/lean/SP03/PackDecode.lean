module
public import SP03.PackSeries

/-! Decoding bounded signed digits. The zero residue forces all the lower coefficients to vanish, including for a denominator divisible by the radix. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

set_option exponentiation.threshold 17000
open Polynomial
noncomputable section

theorem decode (n : ℕ) (p : ℤ[X]) (b : ∀ i<n, (p.coeff i).natAbs < base)
    (d : (base:ℤ)^n ∣ p.eval (base:ℤ)) : X^n ∣ p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have e := congrArg (eval (base:ℤ)) (X_mul_divX_add p)
    rw [eval_add,eval_mul,eval_X,eval_C] at e
    have z : p.coeff 0=0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=↑base)
      · have t := (dvd_pow_self (base:ℤ) (Nat.succ_ne_zero n)).trans d
        rw [← e] at t
        exact (dvd_add_right (dvd_mul_right (base:ℤ) _)).mp t
      · simpa using b 0 (Nat.zero_lt_succ n)
    rw [z,add_zero] at e
    rw [← e,pow_succ'] at d
    have t : (base:ℤ)≠0 := by decide
    have u := ih p.divX (fun i hi => by rw [coeff_divX]; exact b _ (Nat.succ_lt_succ hi))
      ((mul_dvd_mul_iff_left t).mp d)
    have q := X_mul_divX_add p
    rw [z,map_zero,add_zero] at q
    rw [pow_succ',← q]
    exact mul_dvd_mul_left _ u

theorem red_eval (p : ℤ[X]) : red p = ((p.eval (base:ℤ) : ℤ) : RingM) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,eval_add,Int.cast_add,a,b]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,red_C,map_pow,red_X,eval_mul,eval_C,eval_pow,eval_X]
    push_cast
    rfl

theorem coeff_small {p : ℤ[X]} {n v : ℕ} (nlt : n<26)
    (h : mass p ≤ v) (a : v*512^n < base) :
    ∀ i < n+1, (p.coeff i).natAbs < base := by
  intro i hi
  have b : (i:ℕ) ≤ n := by omega
  have t := coefficient_bound p i (by omega)
  have w : (512:ℚ)^i ≤ 512^n := pow_le_pow_right₀ (by norm_num) b
  have d : |(p.coeff i:ℚ)| < (base:ℚ) := by
    refine lt_of_le_of_lt (t.trans (mul_le_mul h w (by positivity) (by positivity))) ?_
    exact_mod_cast a
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at d
  exact_mod_cast d

def Enough (x : Code) (k : ℕ) (b : ℤ) : Prop :=
  x.d*(x.b+b.natAbs)*512^k < base ∧
    (x.v:ℤ) ≡ (x.d:ℤ)*b*(base:ℤ)^k [ZMOD (base:ℤ)^(k+1)]

instance (x : Code) (k : ℕ) (b : ℤ) : Decidable (Enough x k b) := by
  unfold Enough Int.ModEq; infer_instance

theorem Rep.decode_jet {f : Form} {x : Code} (h : Rep f x)
    {k : ℕ} {b : ℤ} (a : k<26) (e : Enough x k b) :
    Leading f k b := by
  obtain ⟨d,p,m,r,t⟩ := h
  let q := p - C ((x.d:ℤ)*b)*X^k
  have g : mass q ≤ ((x.d*(x.b+b.natAbs):ℕ):ℚ) := by
    have s := (mass_mul (C ((x.d:ℤ)*b)) (X^k)).trans (mul_le_mul_of_nonneg_left
      (mass_X_pow k) (mass_nonneg _))
    rw [mass_C,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,mul_one,
      ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at s
    rw [show q = p + -(C ((x.d:ℤ)*b)*X^k) by exact sub_eq_add_neg _ _]
    refine (mass_add _ _).trans ?_
    rw [mass_neg]
    push_cast
    rw [mul_add]
    exact add_le_add m s
  have r₁ : p.eval (base:ℤ) ≡ (x.v:ℤ) [ZMOD (modulus:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ modulus).mp
    rw [← red_eval,Int.cast_natCast,r]
  have v : (base:ℤ)^(k+1) ∣ (modulus:ℤ) := by
    rw [modulus_eq,Nat.cast_pow]
    exact pow_dvd_pow _ a
  have u := (r₁.of_dvd v).trans e.2
  have pdiv : (base:ℤ)^(k+1) ∣ q.eval (base:ℤ) := by
    rw [show q=p-C ((x.d:ℤ)*b)*X^k from rfl,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    exact Int.modEq_iff_dvd.mp u.symm
  have dq := decode (k+1) q (coeff_small a g e.1) pdiv
  have dp : X^(k+1) ∣ C (x.d:ℤ)*(f.a-C b*X^k*f.b) := by
    convert dvd_add ((pow_dvd_pow (X:ℤ[X]) a).trans t) (dvd_mul_of_dvd_left dq f.b) using 1
    unfold q
    rw [map_mul]
    ring
  apply X_pow_dvd_iff.mpr
  intro i hi
  have o := X_pow_dvd_iff.mp dp i hi
  rw [coeff_C_mul] at o
  exact (mul_eq_zero.mp o).resolve_left (by omega)

end
end SP03.Merge.Pack
