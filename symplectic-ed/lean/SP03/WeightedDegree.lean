module
public import SP03.TransverseCount

/-! The full weighted degeneration formula. No assumptions on the
central points or their normal spaces enter the degree identity. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U : ComplexMat m}

def centreCount (m r : ℕ) := weight m r / 2^(m-r)

theorem stratum_product (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Nonempty (Stratum U r ≃ Centre U r × Fin (2^(m-r))) := by
  obtain ⟨e⟩ := label_equiv a r
  have k (z : Centre U r) : Nonempty (localSystem z.property.1 ≃ Fin (2^(m-r))) := by
    obtain ⟨v⟩ := lifts_exact a z.property.1
    rw [z.property.2] at v
    exact ⟨(local_equiv a z.property.1).some.symm.trans v⟩
  exact ⟨e.trans ((Equiv.sigmaCongrRight fun z => (k z).some).trans (Equiv.sigmaEquivProd _ _))⟩

theorem finite_centre (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) : Finite (Centre U r) := by
  obtain ⟨e⟩ := stratum_product a r
  let := finite_stratum a r
  let j : Fin (2^(m-r)) := ⟨0,by positivity⟩
  exact Finite.of_injective (fun z => e.symm (z,j))
    (fun _ _ h => congrArg Prod.fst (e.symm.injective h))

theorem weight_formula (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    weight m r=2^(m-r)*Nat.card (Centre U r) := by
  obtain ⟨e⟩ := stratum_product a r
  rw [weight_eq a,contribution,Nat.card_congr e,Nat.card_prod,Nat.card_fin,mul_comm]

theorem centre_card (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Nat.card (Centre U r) = centreCount m r := by
  rw [centreCount,weight_formula a,Nat.mul_div_cancel_left _ (by positivity)]

theorem centre_spec (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Nonempty (Centre U r ≃ Fin (centreCount m r)) := by
  let := finite_centre a r
  rw [← centre_card a]
  exact ⟨Finite.equivFin _⟩

theorem weight_centre (m r : ℕ) : weight m r=2^(m-r)*centreCount m r := by
  obtain ⟨_,a,_⟩ := witnesses m
  rw [weight_formula a,centre_card a]

theorem degree_centre (m : ℕ) :
    edDegree m = ∑ r : Fin (m+1), 2^(m-r.val)*centreCount m r.val := by
  obtain ⟨_,a,_⟩ := witnesses m
  simp only [← weight_centre,weight_eq a]
  exact rank_partition a

theorem degree_central_matrices (a : AlgebraicIndependent ℚ (flat U)) (d : ℕ) :
    GenericCount m d ↔ d = ∑ r : Fin (m+1), 2^(m-r.val)*Nat.card (Centre U r.val) := by
  simp only [generic_iff_degree,degree_centre,centre_card a,eq_comm]

theorem end_counts (m : ℕ) : centreCount m 0=1 ∧ centreCount m 1=2*m := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨e⟩ := central_one_independent a
  constructor
  · rw [centreCount,(degree_by_rank m).1,Nat.sub_zero,Nat.div_self (by positivity)]
  · rw [← centre_card a]
    exact (Nat.card_congr e).trans (Nat.card_fin _)

theorem complete_degeneration (m : ℕ) :
    (∀ U : ComplexMat m, AlgebraicIndependent ℚ (flat U) →
      Nonempty ({X // critical (rescaled U) X} ≃ Fin (edDegree m)) ∧
      (∀ X, critical (rescaled U) X → central U (limit X) ∧ (limit X).rank ≤ m ∧
        ∀ i j q, (X i j).coeff q ≠ 0 → ∃ k : ℕ, q+1 = (k:ℚ)) ∧
      (∀ Z, central U Z → Nonempty (Above U Z ≃ Fin (2^(m-Z.rank)))) ∧
      (∀ r, Nonempty (Centre U r ≃ Fin (centreCount m r)))) ∧
    edDegree m = ∑ r : Fin (m+1), 2^(m-r.val)*centreCount m r.val :=
  ⟨fun _ a => ⟨count a,fun _ c => ⟨central_at a c,rank_bound (central_at a c),
    laurent_support a c⟩,fun _ => lifts_exact a,centre_spec a⟩,degree_centre _⟩

theorem rank_four_centres (d : ℕ) : GenericCount 4 d ↔
    d=80+4*centreCount 4 2+2*centreCount 4 3+centreCount 4 4 := by
  rw [four_three_weights,weight_centre,weight_centre,weight_centre]
  norm_num

theorem rank_four_alternatives :
    (GenericCount 4 31392 ↔ 4*centreCount 4 2+2*centreCount 4 3+centreCount 4 4=31312) ∧
    (GenericCount 4 65664 ↔ 4*centreCount 4 2+2*centreCount 4 3+centreCount 4 4=65584) := by
  rw [rank_four_centres,rank_four_centres]
  omega

theorem rank_four_from_centres (h₂ : centreCount 4 2=520)
    (h₃ : centreCount 4 3=6816) (h₄ : centreCount 4 4=15600) :
    GenericCount 4 31392 ∧ ¬GenericCount 4 65664 := by
  rw [rank_four_centres,rank_four_centres,h₂,h₃,h₄]
  decide

end SP03.Series
end
