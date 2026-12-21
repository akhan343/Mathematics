module
public import SP03.QuartetBound

/-! Three quarters as a lower exponent for logarithmic growth. -/
@[expose] public section
noncomputable section
namespace SP03.Quartet
open Matrix Matching
open Triple.Packets (mobile_tail double with_one)
variable {m n i j k : ℕ}

theorem factor (n : ℕ) : 85*(n+1)*(n+2)*(n+3)*seq n ≤ seq (n+4) := by
  have h : (n+1)*(n+2)*(n+3)=6*(n+3).choose 3 := by
    rw [show (6:ℕ)=Nat.factorial 3 by decide,← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero]
    rw [show n+3-2=n+1 by omega,show n+3-1=n+2 by omega,Nat.sub_zero]
    ring
  calc
    _ = 85*((n+1)*(n+2)*(n+3))*seq n := by ring
    _ = (n+3).choose 3*(510*seq n) := by rw [h]; ring
    _ ≤ (n+3).choose 3*(512*seq n) := by gcongr; decide
    _ ≤ _ := by rw [seq]; omega

theorem ratio (h : 0<m) : (m+4)^m ≤ 55*m^m := by
  have v : 0<(m:ℝ) := by exact_mod_cast h
  have r : Real.exp 4 ≤ 55 := by
    have k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
    rw [← Real.exp_natCast_mul] at k
    norm_num at k
    exact k.trans (by norm_num)
  have k : ((m:ℝ)+4)^m ≤ 55*(m:ℝ)^m := by
    have a : ((m:ℝ)+4)=(4/(m:ℝ)+1)*m := by field_simp; ring
    rw [a,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
    rwa [← Real.exp_natCast_mul,mul_div_cancel₀ _ v.ne']
  exact_mod_cast k

theorem fourth (m : ℕ) : (3*m^3)^m ≤ seq m^4 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases s : m≤21
    · interval_cases m <;> decide +kernel
    obtain ⟨n,rfl⟩ : ∃ n, m=n+4 := ⟨m-4,by omega⟩
    have a : (3*(n+4)^3)^n ≤ 21^4*seq n^4 := by
      have b := ih n (by omega)
      rw [mul_pow,← pow_mul,Nat.mul_comm 3,pow_mul] at b ⊢
      calc
        _ ≤ 3^n*(55*n^n)^3 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (ratio (by omega)) 3)
        _ = 55^3*(3^n*(n^n)^3) := by ring
        _ ≤ _ := Nat.mul_le_mul (by decide) b
    have e : 21*(3*(n+4)^3) ≤ 85*(n+1)*(n+2)*(n+3) := by
      obtain ⟨p,t⟩ : ∃ p, n=p+18 := ⟨n-18,by omega⟩
      rw [t]
      ring_nf
      gcongr <;> decide
    calc
      _ = (3*(n+4)^3)^n*(3*(n+4)^3)^4 := pow_add _ _ _
      _ ≤ 21^4*seq n^4*(3*(n+4)^3)^4 := Nat.mul_le_mul_right _ a
      _ = (21*(3*(n+4)^3)*seq n)^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ e).trans (factor n)) _

theorem growth (m : ℕ) : (3*m^3)^m ≤ edDegree m ^ 4 :=
  (fourth m).trans (Nat.pow_le_pow_left (lower m) 4)

end SP03.Quartet
