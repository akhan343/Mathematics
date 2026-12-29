module
public import TR31.BinaryShape
public import TR31.BinarySound

/-! Pass from independent columns at a possibly singular specialization to
an orbit statement with separate invertible matrices for the groups. -/

@[expose] public section
noncomputable section
namespace TR31.Binary
open exteriorPower Module Orbit
open Transfer (V)

variable {p n : ℕ}

lemma slot_mem [NeZero n] {g : List ℕ} (hg : Valid p n g) {a : ℕ} (ha : a ∈ g) :
    ιMulti ℂ p (Pi.basisFun ℂ (Fin n) ∘ slot p n a) ∈ masks p n g := by
  by_cases h : Function.Injective (slot p n a)
  · obtain ⟨I,σ,e⟩ := reorder h
    have hI : I.val = support n a := by
      ext k
      have h₁ := (slot_range a (hg a ha).1 (hg a ha).2 k)
      rw [e] at h₁
      have h₂ : (∃ j, (order I ∘ σ) j = k) ↔ (∃ j, order I j = k) := by
        symm; exact σ.surjective.exists
      rw [h₂] at h₁
      rw [show k ∈ I.val ↔ (∃ j, order I j = k) from
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).symm,h₁]
      simp [support]
    have hi := mem_masks ha hI
    rw [e,← Function.comp_assoc,AlternatingMap.map_perm]
    change Equiv.Perm.sign σ • ιMulti_family ℂ p (Pi.basisFun ℂ (Fin n)) I ∈ _
    rw [← basis_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ
    · rw [hσ,one_smul]; exact hi
    · rw [hσ]
      change (-1:ℤ) • wedgeBasis p n I ∈ _
      rw [neg_smul,one_smul]
      exact Submodule.neg_mem _ hi
  · rw [AlternatingMap.map_eq_zero_of_not_injective]
    · exact Submodule.zero_mem _
    · exact fun hf => h hf.of_comp

lemma col_mem {G : List (List ℕ)} {i a : ℕ} (h : (i,a) ∈ columns G) :
    ∃ j : Fin G.length, j.val = i ∧ a ∈ G[j.val] := by
  obtain ⟨_,h₁,h₂⟩ := List.mem_flatten.mp h
  obtain ⟨⟨b,k⟩,hb,rfl⟩ := List.mem_map.mp h₁
  obtain ⟨x,hx,hx'⟩ := List.mem_map.mp h₂
  change (k,x) = (i,a) at hx'
  cases hx'
  obtain ⟨_,hk,he⟩ := List.mem_zipIdx hb
  exact ⟨⟨i,by simpa using hk⟩,rfl,by simpa [he] using hx⟩

open Stationary Stationary.Polynomial Stationary.Exterior MvPolynomial in
lemma good_of_endomorphisms {α : Type} [Fintype α] (S : α → Space p n)
    (L : α → V n →ₗ[ℂ] V n) {r : ℕ}
    (h : r ≤ finrank ℂ ↥(⨆ a, (S a).map (exteriorPower.map p (L a)))) :
    Good S r := by
  classical
  let u : inputs α n → ℂ := fun x => point (LinearMap.toMatrix' (L x.1.1)) x.2
  have he (a : α) : (fromMatrices u a).mulVecLin = L a := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec (L a) x
  have hr : Stationary.rank (realized (Orbit.P S) (Function.curry u)) (labels α) =
      finrank ℂ ↥(⨆ a, (S a).map (exteriorPower.map p (L a))) := by
    rw [Orbit.P,realized_eq,Stationary.rank,labels,Finset.sup_image,Finset.sup_univ_eq_iSup]
    conv => rhs; rw [← (coord ℂ p n).finrank_map_eq _,Submodule.map_iSup]
    apply congrArg (fun X : Submodule ℂ (Stationary.Exterior.V p n ℂ) => finrank ℂ X)
    apply iSup_congr
    intro a
    change (source (Orbit.columns S) a).map (action p (fromMatrices u a)) = _
    rw [columns_span,← Submodule.map_comp,← Submodule.map_comp]
    congr 1
    ext v
    simp [action,he]
  obtain ⟨g,hg,_⟩ := shared_best S S
  refine ⟨g,?_⟩
  rw [hg]
  rw [← hr] at h
  exact h.trans (Polynomial.rank_le _ _ _)

theorem good_of_independent [NeZero n] {G : List (List ℕ)}
    (hg : ∀ g ∈ G, Valid p n g) (h : Independent p n G) :
    Orbit.Good (fun i : Fin G.length => masks p n G[i.val]) (columns G).length := by
  obtain ⟨g,h⟩ := h
  let L : Fin G.length → V n →ₗ[ℂ] V n :=
    fun i => (Pi.basisFun ℂ (Fin n)).constr ℂ (g i)
  apply good_of_endomorphisms _ L
  have hr := finrank_span_eq_card h
  rw [Fintype.card_fin] at hr
  apply hr.ge.trans
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  generalize he : (columns G)[j.val] = x
  obtain ⟨i,a⟩ := x
  obtain ⟨k,rfl,hk⟩ := col_mem (he ▸ List.getElem_mem j.isLt)
  apply Submodule.mem_iSup_of_mem k
  refine ⟨_,slot_mem (hg _ (List.getElem_mem k.isLt)) hk,?_⟩
  rw [map_apply_ιMulti]
  apply congrArg (ιMulti ℂ p)
  funext t
  simp only [L,Function.comp_apply,Basis.constr_basis,he]

#print axioms good_of_independent
end TR31.Binary
