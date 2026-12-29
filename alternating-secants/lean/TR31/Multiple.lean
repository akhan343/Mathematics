module
public import TR31.SixRange
public import TR31.SixA
public import TR31.SixB0
public import TR31.SixB1
public import TR31.SixC0
public import TR31.SixC1
public import TR31.SixD

/-! Five new residual minor computations plus the ordinary (3,6,2) case. -/
@[expose] public section
namespace TR31.Six

lemma six_C (k : ℕ) (hi : Bool) : C (6*k) hi := by
  induction k with
  | zero =>
    cases hi
    · exact C0.seed
    · exact C1.seed
  | succ k ih =>
    rw [Nat.mul_succ]
    exact C_step _ _ ih D.seed

lemma six_B (k : ℕ) (hi : Bool) : B (6*k+6) hi := by
  induction k with
  | zero =>
    cases hi
    · norm_num [B,threshold,first,inc]
      exact B0.seed
    · norm_num [B,threshold,first,inc]
      exact B1.seed
  | succ k ih =>
    rw [Nat.mul_succ]
    apply B_step _ (by omega) _ ih
    exact six_C (k+1) hi

lemma six_A (k : ℕ) (hi : Bool) : A (6*k+6) hi := by
  induction k with
  | zero =>
    cases hi <;> norm_num [A,goal,threshold,show Nat.choose 6 3 = 20 by decide] <;> exact A.seed
  | succ k ih =>
    rw [Nat.mul_succ]
    exact A_step _ (by omega) _ ih (six_B k hi)

/-- No certificate hypotheses. Every determinant in this chain is kernel checked. -/
theorem multiples (k s : ℕ) (hk : 1 ≤ k)
    (hs : s ≤ 2*k*k-k+1 ∨ 2*k*k ≤ s) :
    secantDim 3 (6*k) s = expectedDim 3 (6*k) s := by
  have hh (hi) : A (6*k) hi := by
    obtain ⟨t,rfl⟩ : ∃ t, k = t+1 := ⟨k-1,by omega⟩
    exact six_A t hi
  apply endpoint (by omega) (hh false) (hh true)
  rwa [lower_six k hk,upper_six k hk]

end TR31.Six
