module
public import FR11.HopfMatrices

/-!
# Counting parameters in rational reconstructions

A budget of r real numbers suffices for a property if every subfield of ℝ
containing those numbers has that property. A field containing an algebraically
independent list must cost at least the length of the list.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Cardinal

def Cost (r : ℕ) (P : Subfield ℝ → Prop) : Prop :=
  ∃ s : Finset ℝ, s.card ≤ r ∧ ∀ K : Subfield ℝ, (∀ a ∈ s, a ∈ K) → P K

variable {r s : ℕ} {P Q : Subfield ℝ → Prop}

theorem Cost.free (h : ∀ K, P K) : Cost r P := ⟨∅, by simp, fun K _ => h K⟩

theorem Cost.one (t : ℝ) : Cost 1 (fun K => t ∈ K) := by
  exact ⟨{t}, by simp, fun _ h => h t (by simp)⟩

theorem Cost.map (h : Cost r P) (f : ∀ K, P K → Q K) : Cost r Q := by
  obtain ⟨s,hs,h'⟩ := h
  exact ⟨s,hs,fun K hK => f K (h' K hK)⟩

theorem Cost.increase (h : Cost r P) (le : r ≤ s) : Cost s P := by
  obtain ⟨t,ht,h'⟩ := h
  exact ⟨t,ht.trans le,h'⟩

theorem Cost.merge (h : Cost r P) (g : Cost s Q) :
    Cost (r+s) (fun K => P K ∧ Q K) := by
  obtain ⟨a,ha,h'⟩ := h
  obtain ⟨b,hb,g'⟩ := g
  exact ⟨a ∪ b, (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb),
    fun K hK => ⟨h' K (fun t ht => hK t (Finset.mem_union_left _ ht)),
      g' K (fun t ht => hK t (Finset.mem_union_right _ ht))⟩⟩

theorem Cost.gather {ι : Type} (t : Finset ι) {P : ι → Subfield ℝ → Prop}
    (h : ∀ i, Cost r (P i)) : Cost (t.card*r) (fun K => ∀ i ∈ t, P i K) := by
  choose a ha h' using h
  refine ⟨t.biUnion a, Finset.card_biUnion_le.trans ?_, ?_⟩
  · simpa using (Finset.sum_le_sum (s := t) (fun i _ => ha i))
  · intro K hK i hi
    exact h' i K (fun x hx => hK x (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩))

theorem Cost.allFin {n : ℕ} {P : Fin n → Subfield ℝ → Prop}
    (h : ∀ i, Cost r (P i)) : Cost (n*r) (fun K => ∀ i, P i K) := by
  simpa using Cost.gather Finset.univ h

theorem Cost.omit {n : ℕ} (j : Fin n) {P : Fin n → Subfield ℝ → Prop}
    (h : ∀ i, Cost r (P i)) : Cost ((n-1)*r) (fun K => ∀ i, i ≠ j → P i K) := by
  simpa using Cost.gather (Finset.univ.erase j) h

theorem exists_independent (ι : Type) [Fintype ι] : ∃ f : ι → ℝ, AlgebraicIndependent ℚ f := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hi : Infinite T := by
    constructor
    intro hfinite
    let K := Algebra.adjoin ℚ (Set.range ((↑) : T → ℝ))
    have : Countable K := Function.Injective.countable hT.1.aevalEquiv.symm.injective
    have : Algebra.IsAlgebraic K ℝ := hT.isAlgebraic
    have hc : #ℝ ≤ ℵ₀ :=
      (Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
    rw [Cardinal.mk_real] at hc
    exact Cardinal.aleph0_lt_continuum.not_ge hc
  let f : ι → T := fun i => Infinite.natEmbedding T (Fintype.equivFin ι i).val
  have hf : Function.Injective f := (Infinite.natEmbedding T).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  exact ⟨_,hT.1.comp f hf⟩

theorem independent_lower {ι : Type} [Fintype ι] {f : ι → ℝ}
    (hf : AlgebraicIndependent ℚ f) (hc : Cost r (fun K => ∀ i, f i ∈ K)) :
    Fintype.card ι ≤ r := by
  obtain ⟨s,hs,hK⟩ := hc
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hind : M.Indep (Set.range f) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hf.to_subtype_range
  have hsub : Set.range f ⊆ M.closure (s : Set ℝ) := by
    rintro _ ⟨i,rfl⟩
    have hx : f i ∈ Subfield.closure (s : Set ℝ) :=
      hK _ (fun a ha => Subfield.subset_closure ha) i
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    let S := Algebra.adjoin ℚ (s : Set ℝ)
    change f i ∈ Subalgebra.algebraicClosure S ℝ
    generalize f i = z at hx ⊢
    induction hx using Subfield.closure_induction with
    | mem a ha =>
      rw [Subalgebra.mem_algebraicClosure]
      exact isAlgebraic_algebraMap (A := ℝ) (⟨a,Algebra.subset_adjoin ha⟩ : S)
    | one => exact one_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | neg _ _ ha => exact neg_mem ha
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
    | inv _ _ ha =>
      rw [Subalgebra.mem_algebraicClosure] at ha ⊢
      exact ha.inv
  have hle := hind.encard_le_eRk_of_subset hsub
  rw [M.eRk_closure_eq] at hle
  have hle' := hle.trans (M.eRk_le_encard _)
  change ENat.card (Set.range f) ≤ _ at hle'
  rw [ENat.card_congr (Equiv.ofInjective f hf.injective).symm,
      ENat.card_eq_coe_fintype_card,Set.encard_coe_eq_coe_finsetCard] at hle'
  exact (Nat.cast_le.mp hle').trans hs

end FR11.Hopf.Generic
