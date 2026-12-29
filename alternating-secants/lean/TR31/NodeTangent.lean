module
public import TR31.OrbitNode
public import TR31.BinaryGood
public import TR31.BinaryDual

/-! Geometry of the coordinate tangent masks used in binary tests. -/

@[expose] public section
noncomputable section
namespace TR31.Binary
open exteriorPower Module
variable {p n : ℕ}

theorem finrank_masks_le_card (p n : ℕ) (g : List ℕ) :
    finrank ℂ (masks p n g) ≤ g.toFinset.card := by
  let f : g.toFinset → ⋀[ℂ]^p (Fin n → ℂ) := fun i =>
    if h : (support n i.val).card = p then wedgeBasis p n ⟨_,h⟩ else 0
  have hl : masks p n g ≤ Submodule.span ℂ (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,I,hI,rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨x,List.mem_toFinset.mpr hx⟩,?_⟩
    have hi : (support n x).card = p := hI ▸ I.prop
    simp only [f,dite_eq_left hi]
    exact congrArg (wedgeBasis p n) (Subtype.ext hI.symm)
  exact (Submodule.finrank_mono hl).trans ((finrank_range_le_card _).trans_eq (Fintype.card_coe _))

theorem nodup_masks_of_rank {g : List ℕ} (h : g.length ≤ finrank ℂ (masks p n g)) :
    g.Nodup := by
  have he := le_antisymm g.toFinset_card_le (h.trans (finrank_masks_le_card p n g))
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (g : Multiset ℕ))).mp he

/-- Any ordering of the same exterior coordinates gives a vector in the mask span. -/
theorem tuple_mem {g : List ℕ} {x : ℕ} (hx : x ∈ g) {f : Fin p → Fin n}
    (hf : ∀ i, (∃ j, f j = i) ↔ i ∈ support n x) :
    ιMulti ℂ p (Pi.basisFun ℂ (Fin n) ∘ f) ∈ masks p n g := by
  by_cases h : Function.Injective f
  · obtain ⟨I,σ,e⟩ := reorder h
    have hI : I.val = support n x := by
      ext k
      rw [← hf,e]
      change k ∈ I.val ↔ ∃ j, order I (σ j) = k
      have h₂ : (∃ j, order I j = k) ↔ (∃ j, order I (σ j) = k) := σ.surjective.exists
      rw [← h₂]
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).symm
    have hi := mem_masks hx hI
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

def Ball (g : List ℕ) (I : Finset (Fin n)) : Prop :=
  (∃ x ∈ g, support n x = I) ∧ ∀ i ∈ I, ∀ j ∉ I, ∃ x ∈ g, support n x = insert j (I.erase i)

lemma Ball.compl {g : List ℕ} {I : Finset (Fin n)} (h : Ball g I) :
    Ball (complement n g) Iᶜ := by
  constructor
  · obtain ⟨x,hx,rfl⟩ := h.1
    exact ⟨_,List.mem_map_of_mem hx,complement_support _ _⟩
  · intro i hi j hj
    simp only [Finset.mem_compl,not_not] at hi hj
    obtain ⟨x,hx,he⟩ := h.2 j hj i hi
    refine ⟨_,List.mem_map_of_mem hx,?_⟩
    rw [complement_support,he]
    ext k
    by_cases a : k = i
    · subst k; have hne : i ≠ j := by rintro rfl; contradiction
      simp [hne]
    by_cases b : k = j
    · subst k; simp [a]
    simp [a,b]

lemma Ball.geometry {g : List ℕ} {I : Finset (Fin n)}
    (h : Ball g I) (hp : 0 < p) (hc : I.card = p) (hl : g.length ≤ p*(n-p)+1) :
    ∃ u : Fin p → Transfer.V n, LinearIndependent ℂ u ∧ masks p n g = wedgeTangent ℂ u := by
  let J : Rows p n := ⟨I,hc⟩
  let f := Set.powersetCard.ofFinEmbEquiv.symm J
  let e := Pi.basisFun ℂ (Fin n)
  have hf (i) : (∃ j, f j = i) ↔ i ∈ I :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J i
  have hu := e.linearIndependent.comp f f.injective
  refine ⟨e ∘ f,hu,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨l,y⟩,rfl⟩
    dsimp only
    rw [← e.sum_repr y,AlternatingMap.map_update_sum]
    apply Submodule.sum_mem
    intro k _
    rw [AlternatingMap.map_update_smul]
    apply Submodule.smul_mem
    rw [show Function.update (e ∘ f) l (e k) = e ∘ Function.update (⇑f) l k by
      funext j; by_cases hj : j = l <;> simp [hj]]
    by_cases hki : k ∈ I
    · obtain ⟨j,rfl⟩ := (hf _).mpr hki
      by_cases hj : j = l
      · subst j
        rw [Function.update_eq_self]
        obtain ⟨x,hx,he⟩ := h.1
        apply tuple_mem hx
        simpa only [he] using hf
      · rw [AlternatingMap.map_eq_zero_of_not_injective]
        · exact Submodule.zero_mem _
        intro ha
        exact hj (ha (by simp [hj]))
    · obtain ⟨x,hx,he⟩ := h.2 (f l) ((hf _).mp ⟨l,rfl⟩) k hki
      apply tuple_mem hx
      intro i
      rw [he,Finset.mem_insert,Finset.mem_erase,← hf]
      constructor
      · rintro ⟨j,rfl⟩
        by_cases hj : j = l
        · left; simp [hj]
        rw [Function.update_of_ne hj]
        exact Or.inr ⟨f.injective.ne hj,j,rfl⟩
      · rintro (rfl|⟨hij,j,rfl⟩)
        · exact ⟨l,by simp⟩
        · exact ⟨j,Function.update_of_ne (by rintro rfl; contradiction) _ _⟩
  · rw [wedgeTangent_finrank hp hu,finrank_pi,Fintype.card_fin]
    exact (finrank_masks_le_card _ _ _).trans (g.toFinset_card_le.trans hl)

end TR31.Binary

namespace TR31.Node
open Binary
variable {p n : ℕ}

theorem length_tangent (p n : ℕ) : (tangent p n).length = p*(n-p)+1 := by
  simp [tangent,List.length_flatMap,List.map_const',List.sum_replicate,mul_comm]

lemma center_card (h : p ≤ n) : (support n (full p)).card = p := by
  have he : support n (full p) = Finset.univ.image (Fin.castLE h) := by
    ext i
    simp only [support,full,Finset.mem_filter,Finset.mem_univ,true_and,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [he,Finset.card_image_of_injective _ (Fin.castLE_injective _),Finset.card_fin]

lemma center_mem (p : ℕ) (i : Fin n) : i ∈ support n (full p) ↔ i.val < p := by
  simp [support,full,Nat.testBit_two_pow_sub_one]

lemma exchange_support {i j : Fin n} (hi : i.val < p) :
    support n ((full p ^^^ 2^i.val) ||| 2^j.val) =
      insert j ((support n (full p)).erase i) := by
  ext k
  rw [Finset.mem_insert,Finset.mem_erase,center_mem]
  simp only [support,full,Finset.mem_filter,Finset.mem_univ,true_and,
    Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : i = k
  · subst k; simp [hi,Fin.val_inj,eq_comm (a:=j)]
  · simp [Fin.val_inj,h,Ne.symm h,eq_comm (a:=j),or_comm]

theorem valid_tangent (hp : 0 < p) (hn : p < n) : Binary.Valid p n (tangent p n) := by
  have hf : full p < 2^n := (Nat.sub_lt (by positivity) (by decide) : 2^p-1 < 2^p).trans_le
    (Nat.pow_le_pow_right (by decide) hn.le)
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨hf,center_card hn.le⟩
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  rw [List.mem_reverse,List.mem_range] at hi
  rw [List.mem_range] at hj
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨p+j,by omega⟩
  constructor
  · exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow hf (Nat.pow_lt_pow_right (by decide) a.isLt))
      (Nat.pow_lt_pow_right (by decide) b.isLt)
  · have ha : a ∈ support n (full p) := (center_mem _ _).mpr hi
    have hb : b ∉ support n (full p) := by rw [center_mem]; exact Nat.not_lt_of_ge (Nat.le_add_right _ _)
    rw [exchange_support (i:=a) (j:=b) hi,Finset.card_insert_of_notMem,
      Finset.card_erase_of_mem ha,center_card hn.le]
    · omega
    · exact fun h => hb (Finset.mem_of_mem_erase h)

lemma tangent_ball (p n : ℕ) : Ball (tangent p n) (support n (full p)) := by
  refine ⟨⟨_,List.mem_cons_self,rfl⟩,?_⟩
  intro i hi j hj
  rw [center_mem] at hi hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
  refine ⟨_,?_,exchange_support (j:=j) hi⟩
  apply List.mem_cons.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨i.val,List.mem_reverse.mpr (List.mem_range.mpr hi),by rw [hk]⟩

theorem masks_tangent (hp : 0 < p) (hn : p < n) :
    ∃ u : Fin p → Transfer.V n, LinearIndependent ℂ u ∧
      masks p n (tangent p n) = wedgeTangent ℂ u :=
  (tangent_ball p n).geometry hp (center_card hn.le) (length_tangent p n).le

theorem tangent_complement (_hp : 0 < p) (hn : p < n) :
    ∃ u : Fin (n-p) → Transfer.V n, LinearIndependent ℂ u ∧
      masks (n-p) n (Binary.complement n (tangent p n)) = wedgeTangent ℂ u := by
  apply (tangent_ball p n).compl.geometry (by omega)
  · rw [Finset.card_compl,Fintype.card_fin,center_card hn.le]
  · simp [Binary.complement,length_tangent,Nat.sub_sub_self hn.le,mul_comm]

theorem nodup_tangent (hp : 0 < p) (hn : p < n) : (tangent p n).Nodup := by
  obtain ⟨u,hu,he⟩ := masks_tangent hp hn
  apply nodup_masks_of_rank (p:=p) (n:=n)
  rw [he,length_tangent,wedgeTangent_finrank hp hu]
  simp [Transfer.V]

#print axioms masks_tangent
#print axioms tangent_complement
end TR31.Node
