module
public import RA18.Correlation
@[expose] public section

/-! From a correlated pair to two sets of sample coordinates. -/
open Finset Module Metric
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {E F : Space ι}

def separates (E : Space ι) (s : Finset ι) :=
  ∀ x ∈ E, (∀ i ∈ s, x i = 0) → x = 0

def needed (E : Space ι) (s : Finset ι) :=
  ∀ f : ι → ℝ, supp f ⊆ s → (∀ x ∈ E, f ⬝ᵥ x = 0) → f = 0

lemma trim {s t : Finset ι} (h : separates E s) (hn : needed E t) (ht : t ⊆ s) :
    ∃ u : Finset ι, t ⊆ u ∧ u ⊆ s ∧ u.card ≤ finrank ℝ E ∧ separates E u := by
  classical
  obtain ⟨u,hu,hmin⟩ := exists_min_image
    (s.powerset.filter fun u => t ⊆ u ∧ separates E u) Finset.card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht,h⟩⟩
  obtain ⟨hus,htu,he⟩ := mem_filter.mp hu
  replace hus := mem_powerset.mp hus
  refine ⟨u,htu,hus,?_,he⟩
  let a : ι → (E →ₗ[ℝ] ℝ) := fun i => (LinearMap.proj i).comp E.subtype
  have hi : LinearIndepOn ℝ a u := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    have eq (x) (hx : x ∈ E) : ∑ i ∈ u, f i * x i = 0 := by
      have e := DFunLike.congr_fun hf (⟨x,hx⟩ : E)
      rw [LinearMap.sum_apply] at e
      exact e
    have hz (j) (hj : j ∈ u) (hjt : j ∉ t) : f j = 0 := by
      by_contra hnz
      have hsep : separates E (u.erase j) := by
        intro x hx hx'
        have heq := eq x hx
        rw [← sum_erase_add _ _ hj,sum_eq_zero (s := u.erase j)
          (fun i hi => by rw [hx' i hi,mul_zero]),zero_add] at heq
        apply he x hx
        intro i hi
        by_cases e : i = j
        · exact e.symm ▸ (mul_eq_zero.mp heq).resolve_left hnz
        exact hx' i (mem_erase.mpr ⟨e,hi⟩)
      have ht' : t ⊆ u.erase j := fun i hi => mem_erase.mpr
        ⟨fun e => hjt (e ▸ hi),htu hi⟩
      exact (card_erase_lt_of_mem hj).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans hus),ht',hsep⟩))
    let g := fun i => if i ∈ u then f i else 0
    have hh : g = 0 := by
      apply hn
      · intro i hi
        by_contra hit
        by_cases hiu : i ∈ u
        · exact (memsupp.mp hi) (by simp [g,hiu,hz i hiu hit])
        exact (memsupp.mp hi) (by simp [g,hiu])
      · intro x hx
        simpa [g,dotProduct,ite_mul,sum_ite_mem] using (show
          ∑ i, (if i ∈ u then f i * x i else 0) = 0 by
          rw [sum_ite_mem,univ_inter]; exact eq x hx)
    intro i hi
    simpa [g,hi] using congrFun hh i
  have hd := hi.linearIndependent.fintype_card_le_finrank
  simpa [finrank_linearMap] using hd

lemma cut {u : ι → ℝ} (hu : Elementary E u) (w : ι → ℝ) (hw : w ∈ E)
    (hs : supp w ⊆ supp u) (i : ι) (hi : u i ≠ 0) :
    w = (w i / u i) • u := by
  classical
  let z := w - (w i / u i) • u
  have hsub : supp z ⊆ supp u := by
    intro j hj
    by_contra h
    have h1 := not_ne_iff.mp (mt memsupp.mpr h)
    have h2 := not_ne_iff.mp (mt memsupp.mpr (mt (@hs j) h))
    exact (memsupp.mp hj) (by simp [z,h1,h2])
  apply sub_eq_zero.mp
  by_contra hn
  exact hu.2.2 ⟨z,E.sub_mem hw (E.smul_mem _ hu.1),hn,
    (ssubset_iff_of_subset hsub).mpr ⟨i,memsupp.mpr hi,by simp [z,div_mul_cancel₀ _ hi]⟩⟩

lemma norm_control (s : Finset ι) (h : separates E s) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ E, energy x ≤ K * ∑ i ∈ s, (x i)^2 := by
  let S := sphere (0 : ι → ℝ) 1 ∩ (E : Set (ι → ℝ))
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right E.isClosed_of_finiteDimensional
  let q := fun x : ι → ℝ => ∑ i ∈ s, (x i)^2
  have hn (x) (hx : x ∈ S) : 0 < q x := by
    have hz : x ≠ 0 := by
      intro e
      have := hx.1
      simp [e] at this
    have hm : ∃ i ∈ s, x i ≠ 0 := by
      by_contra! hall
      exact hz (h x hx.2 hall)
    obtain ⟨i,hi,hi'⟩ := hm
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,hi,sq_pos_of_ne_zero hi'⟩
  obtain ⟨C,hC⟩ := hc.bddAbove_image
    (f := fun x => energy x / q x)
    (ContinuousOn.div (by unfold energy; fun_prop) (by unfold q; fun_prop)
      fun x hx => (hn x hx).ne')
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x hx => ?_⟩
  by_cases he : x = 0
  · simp [he,energy]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr he
  have hm : ‖x‖⁻¹ • x ∈ S := by
    refine ⟨?_,E.smul_mem _ hx⟩
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have H := (div_le_iff₀ (hn _ hm)).mp ((hC (Set.mem_image_of_mem _ hm)).trans (le_max_right 1 C))
  simp only [energy,q,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum] at H
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (inv_pos.mpr hp).ne')
  rw [mul_left_comm _ (max 1 C)]
  exact H

set_option maxHeartbeats 800000 in
/-- A minimal vector supplies the smaller sample. Vanishing there enforces
proportionality to the vector. -/
lemma off_sample {u v : ι → ℝ} (hu : Elementary E u) (hv : u ⬝ᵥ v ≠ 0) :
    ∃ S : Finset ι, S.card+1 ≤ finrank ℝ E ∧
      ∃ K : ℝ, 0 < K ∧ ∀ w ∈ E,
        energy (w - ((w ⬝ᵥ v) / (u ⬝ᵥ v)) • u) ≤ K * ∑ i ∈ S, (w i)^2 := by
  classical
  obtain ⟨j,hj⟩ := has_coord hu.2.1
  let s := insert j (supp u)ᶜ
  have h : separates E s := by
    intro w hw he
    have hs : supp w ⊆ supp u := by
      intro i hi
      by_contra hn
      exact (memsupp.mp hi) (he i (mem_insert_of_mem (mem_compl.mpr hn)))
    have e := cut hu w hw hs j hj
    simpa [he j (mem_insert_self _ _)] using e
  have hn : needed E {j} := by
    intro f hf ho
    have eq := ho u hu.1
    unfold dotProduct at eq
    rw [sum_eq_single_of_mem j (mem_univ j) (fun i _ hij => by
      have he : f i = 0 := by
        by_contra h
        exact hij (mem_singleton.mp (hf (memsupp.mpr h)))
      rw [he,zero_mul])] at eq
    ext i
    by_cases hi : f i = 0
    · exact hi
    rw [mem_singleton.mp (hf (memsupp.mpr hi))]
    exact (mul_eq_zero.mp eq).resolve_right hj
  obtain ⟨t,hjt,hts,ht,hsep⟩ := trim h hn (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hjt' := singleton_subset_iff.mp hjt
  let S := t.erase j
  let ev : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => dotProduct_smul c v x }
  let D : Space ι := E ⊓ LinearMap.ker ev
  have hu0 i (hi : i ∈ S) : u i = 0 := by
    have hi' := hts (mem_erase.mp hi).2
    have hc := (mem_insert.mp hi').resolve_left (mem_erase.mp hi).1
    simpa using mem_compl.mp hc
  have hD : separates D S := by
    intro w hw he
    have hprop : w = (w j / u j) • u := by
      apply sub_eq_zero.mp
      refine hsep _ (E.sub_mem hw.1 (E.smul_mem _ hu.1)) (fun i hi => ?_)
      by_cases e : i = j
      · subst i; simp [div_mul_cancel₀ _ hj]
      have hi' : i ∈ S := mem_erase.mpr ⟨e,hi⟩
      simp [he _ hi',hu0 _ hi']
    have horth : v ⬝ᵥ w = 0 := hw.2
    rw [hprop,dotProduct_smul,smul_eq_mul,dotProduct_comm v u] at horth
    rw [hprop,(mul_eq_zero.mp horth).resolve_right hv,zero_smul]
  obtain ⟨K,hK,hbound⟩ := norm_control _ hD
  refine ⟨S,by unfold S; have := card_erase_lt_of_mem hjt'; omega,K,hK,fun w hw => ?_⟩
  apply le_trans (hbound _ ⟨E.sub_mem hw (E.smul_mem _ hu.1),?_⟩)
  · exact le_of_eq (congrArg (K * ·) (sum_congr rfl fun i hi => by simp [hu0 _ hi]))
  · change v ⬝ᵥ (w - _ • u) = 0
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]

end RA18
