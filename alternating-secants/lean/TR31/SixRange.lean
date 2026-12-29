module

public import TR31.SixInduction

@[expose] public section
namespace TR31.Six

structure Seeds : Prop where
  ordinary : ∀ n : ℕ, 6 ≤ n → n < 12 → ∀ hi : Bool, A n hi
  one : ∀ m : ℕ, 3 ≤ m → m < 9 → ∀ hi : Bool, B m hi
  two : ∀ m : ℕ, m < 6 → ∀ hi : Bool, C m hi
  three : D

theorem Seeds.all_two (base : Seeds) (m : ℕ) (hi : Bool) : C m hi := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 6
    · exact base.two m h hi
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+6 := ⟨m-6,by omega⟩
      exact C_step k hi (ih k (by omega)) base.three

theorem Seeds.all_one (base : Seeds) (m : ℕ) (hm : 3 ≤ m) (hi : Bool) : B m hi := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 9
    · exact base.one m hm h hi
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+6 := ⟨m-6,by omega⟩
      exact B_step k (by omega) hi (ih k (by omega) (by omega)) (base.all_two k hi)

theorem Seeds.all_ordinary (base : Seeds) (n : ℕ) (hn : 6 ≤ n) (hi : Bool) : A n hi := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 12
    · exact base.ordinary n hn h hi
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+6 := ⟨n-6,by omega⟩
      exact A_step k (by omega) hi (ih k (by omega) (by omega)) (base.all_one k (by omega) hi)

lemma lower_six (k : ℕ) (hk : 1 ≤ k) : threshold (6*k) false = 2*k*k-k+1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; norm_num [threshold]
    rw [Nat.mul_succ,step _ (by omega),ih (by omega)]
    simp only [inc,Bool.toNat_false]
    have : k ≤ 2*k*k := by nlinarith [Nat.one_le_iff_ne_zero.mpr h]
    rw [show 2*(k+1)*(k+1) = 2*k*k+4*k+2 by ring]
    omega

lemma upper_six (k : ℕ) (hk : 1 ≤ k) : threshold (6*k) true = 2*k*k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; norm_num [threshold]
    rw [Nat.mul_succ,step _ (by omega),ih (by omega)]
    simp only [inc,Bool.toNat_true]
    rw [show 2*(k+1)*(k+1) = 2*k*k+4*k+2 by ring]
    omega

lemma width_bound (n : ℕ) (hn : 6 ≤ n) :
    threshold n true ≤ threshold n false + n/6+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 12
    · interval_cases n <;> norm_num [threshold]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+6 := ⟨n-6,by omega⟩
    have := ih k (by omega) (by omega)
    rw [step k (by omega),step k (by omega)]
    simp only [inc,Bool.toNat_true,Bool.toNat_false]
    omega

end TR31.Six
