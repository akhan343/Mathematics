module
public import SP03.Series
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Distinct integral eigenvalues prohibit cancellation in each Hahn coefficient.
This applies at the walls, where several terms of the polynomial may have
the same lowest exponent. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open HahnSeries
set_option maxHeartbeats 850000
variable {δ : Derivation ℚ ℂ ℂ} {P Q : Polynomial F}

/-- Separation by successively removing a single eigenvalue from a zero sum. -/
theorem eigensum {s : Finset ℕ} {f : ℕ → ℂ}
    (e : ∀ n, δ (f n) = (n:ℂ) * f n) (z : ∑ n ∈ s, f n = 0) :
    ∀ n ∈ s, f n = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at z
    have d := congrArg δ z
    simp only [map_add,map_sum,e,map_zero] at d
    have w : ∑ n ∈ s, ((n:ℂ) - i) * f n = 0 := by
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
      linear_combination d - (i:ℂ) * z
    have t := ih (f:=fun n => ((n:ℂ) - i) * f n) (by
      intro n
      simp only [Derivation.leibniz,smul_eq_mul,map_sub,Derivation.map_natCast,e]
      ring) w
    have u (n : ℕ) (hn : n ∈ s) : f n = 0 := by
      have b : (n:ℂ) ≠ i := by exact_mod_cast (show n ≠ i from fun a => hi (a ▸ hn))
      exact (mul_eq_zero.mp (t n hn)).resolve_left (sub_ne_zero.mpr b)
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl|a
    · rwa [Finset.sum_eq_zero u,add_zero] at z
    exact u n a

theorem weight_coeff (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (n : ℕ) (t : ℚ) : δ ((P.coeff n).coeff t) = (n:ℂ) * (P.coeff n).coeff t := by
  have w := congrArg (fun x : F => x.coeff t) (p n)
  rw [coeff_diff,zero_mul,zero_mul,zero_add] at w
  rw [← map_natCast (C : ℂ →+* F) n] at w
  exact w.trans (coeff_single_zero_mul)

theorem expand_at (P : Polynomial F) (r t : ℚ) {d : ℕ} (e : P.natDegree < d) :
    (P.eval (single r 1)).coeff t =
      ∑ n ∈ Finset.range d, (P.coeff n).coeff (t - (n:ℚ)*r) := by
  rw [Polynomial.eval_eq_sum_range' e,HahnSeries.coeff_sum]
  simp only [single_pow,one_pow,coeff_mul_single,mul_one,nsmul_eq_mul]

theorem coeff_vanish (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    {r t : ℚ} (z : (P.eval (single r 1)).coeff t = 0) (n : ℕ) :
    (P.coeff n).coeff (t - (n:ℚ)*r) = 0 := by
  rw [expand_at P r t (d:=P.natDegree+n+1) (by omega)] at z
  exact eigensum (fun i => weight_coeff p i (t - (i:ℚ)*r)) z n
    (Finset.mem_range.mpr (by omega))

theorem coeff_compare (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (q : ∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n)
    {r t u : ℚ} {c : ℂ} (d : δ c = 0)
    (z : (P.eval (single r 1)).coeff t = c * (Q.eval (single r 1)).coeff u)
    (n : ℕ) :
    (P.coeff n).coeff (t - (n:ℚ)*r) = c * (Q.coeff n).coeff (u - (n:ℚ)*r) := by
  let N := P.natDegree + Q.natDegree + n + 1
  rw [expand_at P r t (d:=N) (by unfold N; omega),expand_at Q r u (d:=N) (by unfold N; omega),
      Finset.mul_sum,← sub_eq_zero,← Finset.sum_sub_distrib] at z
  apply sub_eq_zero.mp
  refine eigensum (δ:=δ) (f:=fun i => (P.coeff i).coeff (t - (i:ℚ)*r) -
    c * (Q.coeff i).coeff (u - (i:ℚ)*r)) ?_ z n (Finset.mem_range.mpr (by unfold N; omega))
  intro i
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,weight_coeff p,weight_coeff q,d]
  ring

end SP03.Series.PoleVariation
end

