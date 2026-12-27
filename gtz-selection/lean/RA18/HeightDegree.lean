module
public import RA18.HeightExplicit
public import RA18.Cutoff
@[expose] public section

/-! Simultaneous degree and coefficient bounds for the polynomial of the fixed-rank gap. -/
open Finset Polynomial Matrix
noncomputable section

namespace RA18.Penalty

def InnerDegree (p : Bi) (n : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ n

namespace InnerDegree
variable {p q : Bi} {m n : ℕ}

lemma mul (hp : InnerDegree p m) (hq : InnerDegree q n) : InnerDegree (p*q) (m+n) := by
  intro k
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp i.1) (hq i.2))

lemma signed (hp : InnerDegree p m) (u : ℤˣ) : InnerDegree (u • p) m := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simpa using hp
  intro i
  simpa using hp i

lemma prod {κ : Type} (s : Finset κ) (f : κ → Bi) (h : ∀ i, InnerDegree (f i) 1) :
    InnerDegree (∏ i ∈ s, f i) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    by_cases h : i = 0 <;> simp [h,coeff_one]
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,add_comm]
    exact (h a).mul ih

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma determinant (A : Matrix κ κ Bi) (h : ∀ i j, InnerDegree (A i j) 1) :
    InnerDegree A.det (Fintype.card κ) := by
  intro k
  rw [Matrix.det_apply,finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hh := prod univ (fun i => A (σ i) i) (fun i => h _ _)
  rw [card_univ] at hh
  exact hh.signed _ k

omit [Fintype κ] in
lemma pencil_entry (B : Matrix κ κ ℤ[X]) (L : ℕ) (i j : κ) :
    InnerDegree (pencil B L i j) 1 := by
  intro n
  rw [pencil,Matrix.of_apply,coeff_sub,coeff_map]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · by_cases hi : i=j
    · rw [ite_eq_left hi,C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_apply]
      split <;> simp
    simp [hi]
  simp

end InnerDegree

theorem output_degree {κ : Type} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℤ[X]) (L : ℕ) :
    (output B L).natDegree ≤ Fintype.card κ :=
  InnerDegree.determinant (pencil B L) (InnerDegree.pencil_entry B L)
    (eliminant B L).natTrailingDegree

end RA18.Penalty

namespace RA18.Height
open Penalty
variable {m r : ℕ}

theorem design_degree (hm : m ≤ Higher.count r) :
    (designEquation m r).natDegree ≤ 12 ^ varCount r := by
  unfold designEquation equationFor
  apply (output_degree _ _).trans
  simp only [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.pow_le_pow_left (exponent_le hm) _).trans
    (Nat.pow_le_pow_right (by decide) (variables_le hm))

theorem bounded_polynomial (hr : 0 < r) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ 12 ^ varCount r ∧
      weight p ≤ explicitHeight r ∧
      p.eval₂ (Int.castRingHom ℝ) (1 - (ceilingSq r)⁻¹) = 0 := by
  obtain ⟨m,hm,h⟩ := exists_design hr
  obtain ⟨hne,he⟩ := annihilates _ _ _ h
  refine ⟨designEquation m r,hne,design_degree hm,?_,he⟩
  unfold designEquation equationFor
  exact (output_weight _ _ _ _).trans (explicit_bound hm)

#print axioms bounded_polynomial
end RA18.Height
