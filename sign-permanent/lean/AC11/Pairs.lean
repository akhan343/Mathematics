module
public import AC11.Matching

/-! A structural obstruction for repeated rows. -/
@[expose] public section
namespace AC11
open Finset Equiv
noncomputable section
variable {n : ℕ}

theorem col_balance (A B C D : Mat n) (j : Fin n)
    (hs : ∀ i, A i j + B i j = C i j + D i j)
    (he : ∀ i k, k ≠ j → A i k = B i k ∧ A i k = C i k ∧ A i k = D i k) :
    per A + per B = per C + per D := by
  simp only [per_eq_permanent,Matrix.permanent,← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have eq (M : Mat n) (h : ∀ i k, k ≠ j → A i k = M i k) :
      (∏ i, M (σ i) i) = M (σ j) j * ∏ i ∈ univ.erase j, A (σ i) i := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    exact prod_congr rfl fun k hk => (h _ _ (mem_erase.mp hk).1).symm
  rw [eq A (fun _ _ _ => rfl),eq B (fun i k h => (he i k h).1),
    eq C (fun i k h => (he i k h).2.1),eq D (fun i k h => (he i k h).2.2),
    ← add_mul,← add_mul,hs]

def fixed (τ : Perm (Fin n)) := univ.filter fun i => τ i = i
def paired (A : Mat n) (τ : Perm (Fin n)) : Prop := ∀ i j, A (τ i) j = A i j

theorem pair_column {A B : Mat n} (ha : Sign A) (hb : Sign B)
    {τ : Perm (Fin n)} (ht : Function.Involutive τ)
    (pa : paired A τ) (pb : paired B τ) (hf : ∀ i, τ i = i → ∀ j, A i j = B i j)
    (j : Fin n) (he : ∀ i k, k ≠ j → A i k = B i k) :
    2*q n ∣ per A - per B := by
  let C : Mat n := Matrix.of fun i k => if i < τ i then A i k else B i k
  have hc : Sign C := by
    intro i k
    simp only [C, Matrix.of_apply]
    split <;> first | exact ha i k | exact hb i k
  have hmid : per A + per B = per C + per (C.submatrix τ id) := by
    apply col_balance _ _ _ _ j
    · intro i
      simp only [C,Matrix.submatrix_apply,Matrix.of_apply,id_eq,ht i,pa i,pb i]
      rcases lt_trichotomy i (τ i) with h|h|h
      · simp [h,not_lt.mpr h.le]
      · simp [hf i h.symm j,h.symm]
      · simp [h,not_lt.mpr h.le,add_comm]
    · intro i k hk
      simp only [C,Matrix.submatrix_apply,Matrix.of_apply,id_eq,ht i,pa i,pb i,he i k hk,
        ite_self, and_self]
  rw [show per (C.submatrix τ id) = per C from permute_per C τ (Equiv.refl _)] at hmid
  have hh := mul_dvd_mul_left (2 : ℤ) (dvd_sub (divisibility ha) (divisibility hc))
  rwa [show 2*(per A-per C) = per A-per B by omega] at hh

theorem pair_invariance {A B : Mat n} (ha : Sign A) (hb : Sign B)
    {τ : Perm (Fin n)} (ht : Function.Involutive τ)
    (pa : paired A τ) (pb : paired B τ) (hf : ∀ i, τ i = i → ∀ j, A i j = B i j) :
    2*q n ∣ per A - per B := by
  let mix (s : Finset (Fin n)) : Mat n := Matrix.of fun i j => if j ∈ s then B i j else A i j
  have hsign (s) : Sign (mix s) := by
    intro i j
    simp only [mix,Matrix.of_apply]
    split <;> first | exact ha i j | exact hb i j
  have hp (s) : paired (mix s) τ := by
    intro i j
    simp only [mix,Matrix.of_apply,pa i,pb i]
  have main (s) : 2*q n ∣ per A - per (mix s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : mix ∅ = A := by ext; simp [mix]
      simp [he]
    | @insert j s hj ih =>
      have H := pair_column (hsign s) (hsign (insert j s)) ht (hp _) (hp _)
        (by intro i hi k; simp [mix,hf i hi]) j (by intro i k h; simp [mix,h])
      simpa only [sub_add_sub_cancel] using dvd_add ih H
  have he : mix univ = B := by ext; simp [mix]
  simpa only [he] using main univ

def erasePairs (A : Mat n) (τ : Perm (Fin n)) : Mat n :=
  Matrix.of fun i j => if τ i = i then A i j else 1

theorem erased_sign {A : Mat n} (ha : Sign A) (τ : Perm (Fin n)) : Sign (erasePairs A τ) := by
  intro i j
  simp only [erasePairs,Matrix.of_apply]
  split <;> first | exact ha i j | simp

theorem erase_congruence {A : Mat n} (ha : Sign A) {τ : Perm (Fin n)}
    (ht : Function.Involutive τ) (pa : paired A τ) :
    2*q n ∣ per A - per (erasePairs A τ) := by
  apply pair_invariance ha (erased_sign ha τ) ht pa
  · intro i j
    simp only [erasePairs,Matrix.of_apply,ht i,pa i,eq_comm (a := i) (b := τ i)]
  · intro i hi j
    simp [erasePairs,hi]

theorem rook_vanish (B : Mat n) (s : Finset (Fin n))
    (hz : ∀ i ∉ s, ∀ j, B i j = 0) {k : ℕ} (hk : s.card < k) :
    rooks B k = 0 := by
  apply sum_eq_zero
  intro t ht
  have hns : ¬ t ⊆ s := by
    intro h
    have := card_le_card h
    have := (mem_filter.mp ht).2
    omega
  obtain ⟨i,hi,his⟩ := not_subset.mp hns
  apply sum_eq_zero
  intro e _
  exact prod_eq_zero (mem_univ (⟨i,hi⟩ : ↥t)) (hz i his _)

/-- Every exact extremizer must pass this test for every pairing of equal rows. -/
theorem fixed_obstruction {A : Mat n} (ha : Sign A) (hs : Sharp A)
    {τ : Perm (Fin n)} (ht : Function.Involutive τ) (pa : paired A τ) :
    ∃ j ≤ (fixed τ).card, pop (n-j) = level n := by
  let B := negatives (erasePairs A τ)
  have he := parity B
  rw [show board B = erasePairs A τ from recover (erased_sign ha τ)] at he
  by_contra! h
  have hz : lead B = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · next hj =>
      exact rook_vanish B (fixed τ) (by
        intro i hi c
        simp [fixed] at hi
        simp [B,negatives,erasePairs,hi])
        (lt_of_not_ge (fun hh => h j hh hj))
    · rfl
  rw [hz,mul_zero,sub_zero] at he
  exact hs (by simpa using dvd_add (erase_congruence ha ht pa) he)

theorem extremal_obstruction {A : Mat n} (ha : Sign A) (he : per A = q n)
    {τ : Perm (Fin n)} (ht : Function.Involutive τ) (pa : paired A τ) :
    ∃ j ≤ (fixed τ).card, pop (n-j) = level n := by
  apply fixed_obstruction ha _ ht pa
  intro h
  rw [he] at h
  have := Int.le_of_dvd (q_pos n) h
  have := q_pos n
  omega

end
end AC11
