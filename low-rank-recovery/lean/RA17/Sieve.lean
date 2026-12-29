import RA17.Formula

/-! A single integer built from the sizes of common non-neighbourhoods
encodes the minimum size of a cover. No search over tuples in this formula. -/
namespace RA17.Sieve
open Finset

variable {α β : Type} [DecidableEq β]
variable (U : Finset α) (V : Finset β) (hit : α → β → Bool)

def missed (C : Finset α) : Finset β := V.filter fun y => ∀ x ∈ C, hit x y = false
def available (T : Finset β) : Finset α := U.filter fun x => ∀ y ∈ T, hit x y = false
def covers : Finset (Finset α) := U.powerset.filter fun C => missed V hit C = ∅

def value (b : ℕ) : ℤ :=
  ∑ T ∈ V.powerset, (-1:ℤ)^T.card * (1 + (b:ℤ))^(available U hit T).card

theorem covers_iff {C : Finset α} : C ∈ covers U V hit ↔
    C ⊆ U ∧ ∀ y ∈ V, ∃ x ∈ C, hit x y = true := by
  simp [covers, missed, Finset.ext_iff]

omit [DecidableEq β] in
private theorem restrict_left (T : Finset β) :
    (available U hit T).powerset =
    U.powerset.filter fun C => ∀ x ∈ C, ∀ y ∈ T, hit x y = false := by
  ext C
  simp only [available,mem_powerset,mem_filter,subset_iff]
  grind

omit [DecidableEq β] in
private theorem restrict_right (C : Finset α) :
    (missed V hit C).powerset =
    V.powerset.filter fun T => ∀ x ∈ C, ∀ y ∈ T, hit x y = false := by
  ext T
  simp only [missed,mem_powerset,mem_filter,subset_iff]
  grind

theorem expansion (b : ℕ) :
    value U V hit b = ((∑ C ∈ covers U V hit, b^C.card : ℕ) : ℤ) := by
  have ha (T : Finset β) : (1+(b:ℤ))^(available U hit T).card =
      ∑ C ∈ (available U hit T).powerset, (b:ℤ)^C.card := by
    simpa using (prod_one_add (f := fun _ : α => (b:ℤ)) (available U hit T))
  unfold value
  simp_rw [ha, restrict_left, sum_filter, mul_sum, mul_ite_zero]
  rw [sum_comm]
  simp only [covers, Nat.cast_sum,sum_filter]
  refine sum_congr rfl fun C _ => ?_
  simp_rw [← sum_filter, ← restrict_right, ← sum_mul,
    sum_powerset_neg_one_pow_card, ite_mul,one_mul,zero_mul]
  split <;> simp

def bits (U : Finset α) := U.card + 1

def readout : ℕ :=
  (value U V hit (2^bits U)).natAbs.factorization 2 / bits U

theorem extract {k : ℕ} (small : ∀ C ∈ covers U V hit, k ≤ C.card)
    (attains : ∃ C ∈ covers U V hit, C.card = k) : readout U V hit = k := by
  let A := covers U V hit
  let B := 2^bits U
  let G := A.filter fun C => C.card = k
  let W := ∑ C ∈ A, B^C.card
  have hb : 0 < B := by unfold B; positivity
  have hg : 0 < G.card := card_pos.mpr (by
    obtain ⟨C,hc,he⟩ := attains
    exact ⟨C,mem_filter.mpr ⟨hc,he⟩⟩)
  have hlt : G.card < B := by
    have hsub : G ⊆ U.powerset :=
      (filter_subset _ _).trans (filter_subset _ _)
    apply (card_le_card hsub).trans_lt
    rw [card_powerset]
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _)
  have hw : 0 < W := by
    obtain ⟨C,hc,_⟩ := attains
    exact sum_pos' (by intros; omega) ⟨C,hc,pow_pos hb _⟩
  have lo : B^k ∣ W := dvd_sum fun C hc => Nat.pow_dvd_pow _ (small C hc)
  have hi : ¬ B^(k+1) ∣ W := by
    intro h
    have he : W = B^k * G.card + ∑ C ∈ A with ¬C.card = k, B^C.card := by
      rw [show W = ∑ C ∈ A, B^C.card from rfl, ← sum_filter_add_sum_filter_not A
        (fun C => C.card = k)]
      congr 1
      calc
        _ = ∑ _C ∈ G, B^k := sum_congr rfl fun C hc => by rw [(mem_filter.mp hc).2]
        _ = _ := by rw [sum_const, smul_eq_mul,mul_comm]
    have htail : B^(k+1) ∣ ∑ C ∈ A with ¬C.card = k, B^C.card := by
      apply dvd_sum
      intro C hc
      obtain ⟨hC,hn⟩ := mem_filter.mp hc
      exact Nat.pow_dvd_pow _ (by have := small C hC; omega)
    rw [he, Nat.dvd_add_left htail, pow_succ] at h
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hg (Nat.dvd_of_mul_dvd_mul_left (pow_pos hb _) h))
  rw [readout,expansion,Int.natAbs_natCast]
  change W.factorization 2 / bits U = k
  rw [Nat.factorization_def _ Nat.prime_two]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm, ← Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hw.ne', pow_mul]
    exact lo
  · rw [Nat.mul_comm, ← not_le, ← Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hw.ne',
      pow_mul]
    exact hi

#print axioms expansion
#print axioms extract
end RA17.Sieve
