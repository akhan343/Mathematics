module
public import SP03.CensusValue

/-! A sharp degree-96 certificate for the rank-three count over the free locus. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

variable {a : D}
open Polynomial

def eliminates (a : D) (p : Polynomial Values) :=
  ∀ Y, critical (diagonal a) Y → free Y → eval (label Y) p=0

theorem polynomial_bound (h : AlgebraicIndependent ℚ a) {p : Polynomial Values}
    (e : eliminates a p) (k : p≠0) : Nat.card (Classes a) ≤ p.natDegree := by
  classical
  let := finite_diag (by decide) h
  let := Fintype.ofFinite (Classes a)
  have b : Finset.univ.image (scalar a) ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots k).mpr
    induction y using Quotient.inductionOn with
    | _ Y => exact e _ Y.val.property Y.property
  have t := ((Finset.card_le_card b).trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
  rwa [Finset.card_image_of_injective _ scalar_inj,Finset.card_univ,← Nat.card_eq_fintype_card] at t

theorem attained (h : AlgebraicIndependent ℚ a) :
    ∃ p : Polynomial Values, p.Monic ∧ eliminates a p ∧ p.natDegree=Nat.card (Classes a) := by
  classical
  let := finite_diag (by decide) h
  let := Fintype.ofFinite (Classes a)
  refine ⟨∏ g : Classes a, (X-C (scalar a g)),monic_prod_X_sub_C _ _,?_,?_⟩
  · intro Y c k
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ
      (Quotient.mk _ (⟨⟨Y,c⟩,k⟩ : OpenPts a) : Classes a)) (by rw [eval_sub,eval_C,eval_X]; exact sub_self _)
  · rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [Nat.card_eq_fintype_card]

theorem sharp (h : AlgebraicIndependent ℚ a) : GenericCount 3 544 ↔
    ∃ p : Polynomial Values, p≠0 ∧ p.natDegree≤96 ∧ eliminates a p := by
  rw [orbit_test h]
  constructor
  · intro b
    obtain ⟨p,z,e,t⟩ := attained h
    exact ⟨p,z.ne_zero,t.le.trans b,e⟩
  · rintro ⟨p,k,b,e⟩
    exact (polynomial_bound h e k).trans b

theorem necessary (h : AlgebraicIndependent ℚ a) {p : Polynomial Values}
    (e : eliminates a p) (k : p≠0) : 96 ≤ p.natDegree :=
  (minimum h).trans (polynomial_bound h e k)

end SP03.Triple.Census
