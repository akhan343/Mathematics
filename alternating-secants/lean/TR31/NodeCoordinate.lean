module
public import TR31.NodeTangent
public import TR31.OrbitList

/-! # Coordinate stars, faces and lines -/
@[expose] public section
noncomputable section
namespace TR31.Binary
open Module exteriorPower
open Transfer (V)
variable {p n : ℕ} {g : List ℕ}

lemma masks_reverse (p n : ℕ) (g : List ℕ) : masks p n g.reverse = masks p n g := by
  simp [masks]

lemma valid_complement {p n : ℕ} {g : List ℕ} (h : Valid p n g) :
    Valid (n-p) n (complement n g) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨Nat.xor_lt_two_pow (Nat.sub_lt (by positivity) (by decide)) (h x hx).1,
    by rw [complement_support,Finset.card_compl,Fintype.card_fin,(h x hx).2]⟩

lemma complement_complement (n : ℕ) (g : List ℕ) :
    complement n (complement n g) = g := by
  simp [complement,Function.comp_def,← Nat.xor_assoc]

lemma support_inj {x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (he : support n x = support n y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n
  · have h : (⟨i,hi⟩ : Fin n) ∈ support n x ↔ (⟨i,hi⟩ : Fin n) ∈ support n y := by rw [he]
    simpa [support] using h
  · have hle := Nat.pow_le_pow_right (n:=2) (by decide) (show n ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hle),Nat.testBit_lt_two_pow (hy.trans_le hle)]

lemma finrank_masks (h : Valid p n g) (hd : g.Nodup) :
    finrank ℂ (masks p n g) = g.length := by
  let f (x : ↥g.toFinset) : Rows p n :=
    ⟨support n x.val,(h x (List.mem_toFinset.mp x.property)).2⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (support_inj (h x (List.mem_toFinset.mp x.property)).1
      (h y (List.mem_toFinset.mp y.property)).1 (congrArg Subtype.val he))
  have hs : Submodule.span ℂ (Set.range (wedgeBasis p n ∘ f)) ≤ masks p n g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact mem_masks (List.mem_toFinset.mp x.property) (I:=f x) rfl
  have hm := Submodule.finrank_mono hs
  rw [finrank_span_eq_card ((wedgeBasis p n).linearIndependent.comp _ hi),Fintype.card_coe,
    List.toFinset_card_of_nodup hd] at hm
  exact le_antisymm ((finrank_masks_le_card _ _ _).trans g.toFinset_card_le) hm

def Extends (g : List ℕ) (I : Finset (Fin n)) : Prop :=
  ∀ j ∉ I, ∃ x ∈ g, support n x = insert j I

lemma Extends.subspace {I : Finset (Fin n)} (h : Extends g I)
    {f : Fin p → Fin n} (hf : ∀ i, (∃ j, f j=i) ↔ i ∈ I) :
    Transfer.star (Pi.basisFun ℂ (Fin n) ∘ f) ≤ masks (p+1) n g := by
  let e := Pi.basisFun ℂ (Fin n)
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  change ιMulti ℂ (p+1) (Fin.cons v (e ∘ f)) ∈ _
  rw [← Transfer.prepend_apply,← e.sum_repr v,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul,LinearMap.smul_apply,Transfer.prepend_apply]
  apply Submodule.smul_mem
  by_cases hk : k ∈ I
  · obtain ⟨j,rfl⟩ := (hf _).mpr hk
    rw [AlternatingMap.map_eq_zero_of_not_injective]
    · exact Submodule.zero_mem _
    intro hin
    exact Fin.succ_ne_zero j (hin (by simp))
  · obtain ⟨x,hx,he⟩ := h k hk
    rw [show Fin.cons (e k) (e ∘ f) = e ∘ Fin.cons k f by
      funext i; cases i using Fin.cases <;> rfl]
    apply tuple_mem hx
    intro i
    simp only [Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,hf,he,Finset.mem_insert]
    exact or_congr eq_comm Iff.rfl

lemma Extends.geometry {I : Finset (Fin n)} (h : Extends g I)
    (hc : I.card=p) (hl : g.length ≤ n-p) :
    ∃ u : Fin p → V n, LinearIndependent ℂ u ∧ masks (p+1) n g = Transfer.star u := by
  let J : Rows p n := ⟨I,hc⟩
  let f := Set.powersetCard.ofFinEmbEquiv.symm J
  let e := Pi.basisFun ℂ (Fin n)
  have hu := e.linearIndependent.comp f f.injective
  refine ⟨e ∘ f,hu,Eq.symm (Submodule.eq_of_le_of_finrank_le
    (h.subspace (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J)) ?_)⟩
  rw [Transfer.star_rank hu]
  exact (finrank_masks_le_card _ _ _).trans (g.toFinset_card_le.trans hl)

lemma Extends.face_subspace {I : Finset (Fin n)} (h : Extends g I)
    {f : Fin (p+1) → Fin n} (hi : Function.Injective f)
    (hf : ∀ i, (∃ j, f j=i) ↔ i ∉ I) :
    Transfer.faces (Pi.basisFun ℂ (Fin n) ∘ f) ≤ masks p n (complement n g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  obtain ⟨x,hx,he⟩ := h (f l) ((hf _).mp ⟨l,rfl⟩)
  apply tuple_mem (List.mem_map_of_mem (f:=fun x => (2^n-1) ^^^ x) hx) (f:=f ∘ l.succAbove)
  intro i
  rw [complement_support,he,Finset.mem_compl,Finset.mem_insert,not_or,← hf]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨fun e => Fin.succAbove_ne _ _ (hi e),_,rfl⟩
  · rintro ⟨hij,j,rfl⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ l by rintro rfl; contradiction)
    exact ⟨k,rfl⟩

lemma Extends.face_geometry {I : Finset (Fin n)} (h : Extends g I)
    (hc : Iᶜ.card=p+1) (hl : g.length ≤ p+1) :
    ∃ u : Fin (p+1) → V n, LinearIndependent ℂ u ∧ masks p n (complement n g) = Transfer.faces u := by
  let J : Rows (p+1) n := ⟨Iᶜ,hc⟩
  let f := Set.powersetCard.ofFinEmbEquiv.symm J
  let e := Pi.basisFun ℂ (Fin n)
  have hf (i) : (∃ j, f j=i) ↔ i ∉ I :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J i).trans Finset.mem_compl
  have hu := e.linearIndependent.comp f f.injective
  refine ⟨e ∘ f,hu,Eq.symm (Submodule.eq_of_le_of_finrank_le (h.face_subspace f.injective hf) ?_)⟩
  rw [Transfer.faces_rank hu]
  exact (finrank_masks_le_card _ _ _).trans
    ((complement n g).toFinset_card_le.trans (by simpa [complement] using hl))

lemma one_geometry (h : Valid p n g) (hl : g.length = 1) :
    ∃ u : Fin p → V n, LinearIndependent ℂ u ∧
      masks p n g = Submodule.span ℂ {ιMulti ℂ p u} := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  let J : Rows p n := ⟨support n x,(h x (by simp)).2⟩
  let f := Set.powersetCard.ofFinEmbEquiv.symm J
  let e := Pi.basisFun ℂ (Fin n)
  have hu := e.linearIndependent.comp f f.injective
  refine ⟨e ∘ f,hu,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact tuple_mem (List.mem_singleton_self x)
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J)
  · rw [finrank_span_singleton (Transfer.simple_ne hu)]
    exact (finrank_masks_le_card _ _ _).trans [x].toFinset_card_le

end TR31.Binary

namespace TR31.Node
open Binary
open Transfer (V)
variable {p n : ℕ}

lemma full_lt (h : p ≤ n) : full p < 2^n :=
  (Nat.sub_lt (by positivity) (by decide) : 2^p-1 < 2^p).trans_le
    (Nat.pow_le_pow_right (by decide) h)

lemma support_extend (x : ℕ) (i : Fin n) :
    support n (x ||| 2^i.val) = insert i (support n x) := by
  ext j
  simp [support,Nat.testBit_or,Nat.testBit_two_pow,Fin.val_inj,or_comm,eq_comm (a:=i)]

lemma stars_cover (hp : 0<p) (hn : p<n) :
    Extends (stars p n) (support n (full (p-1))) := by
  intro j hj
  rw [center_mem] at hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
  refine ⟨_,?_,support_extend _ j⟩
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),by rw [hk]⟩

lemma length_stars (p n : ℕ) : (stars p n).length = n-p+1 := by simp [stars]

lemma length_faces (hn : p≤n) : (faces p n).length = p+1 := by
  simp [faces,Binary.complement,length_stars,Nat.sub_sub_self hn]

lemma valid_stars (hp : 0<p) (hn : p<n) : Binary.Valid p n (stars p n) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hj
  let k : Fin n := ⟨p-1+j,by omega⟩
  have he : k ∉ support n (full (p-1)) := by rw [center_mem]; simp [k]
  exact ⟨Nat.or_lt_two_pow (full_lt (by omega)) (Nat.pow_lt_pow_right (by decide) k.isLt),
    by rw [support_extend _ k,Finset.card_insert_of_notMem he,center_card (by omega)]; omega⟩

lemma valid_faces (hp : 0<p) (hn : p<n) : Binary.Valid p n (faces p n) := by
  have h := valid_complement (valid_stars (p:=n-p) (n:=n) (by omega) (by omega))
  rw [Nat.sub_sub_self hn.le] at h
  exact fun x hx => h x (List.mem_reverse.mp hx)

lemma valid_point (hn : p ≤ n) : Binary.Valid p n [full p] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact ⟨full_lt hn,center_card hn⟩

lemma masks_stars (hn : p+1<n) :
    ∃ u : Fin p → V n, LinearIndependent ℂ u ∧ masks (p+1) n (stars (p+1) n) = Transfer.star u :=
  (stars_cover (by omega) hn).geometry (center_card (by omega)) (by rw [length_stars]; omega)

lemma masks_faces (hp : 0<p) (hn : p<n) :
    ∃ u : Fin (p+1) → V n, LinearIndependent ℂ u ∧ masks p n (faces p n) = Transfer.faces u := by
  rw [faces,masks_reverse]
  apply (stars_cover (p:=n-p) (n:=n) (by omega) (by omega)).face_geometry
  · rw [Finset.card_compl,Fintype.card_fin,center_card (by omega)]
    omega
  · rw [length_stars]
    omega

lemma masks_point (hn : p ≤ n) :
    ∃ u : Fin p → V n, LinearIndependent ℂ u ∧
      masks p n [full p] = Submodule.span ℂ {exteriorPower.ιMulti ℂ p u} :=
  one_geometry (valid_point hn) rfl

#print axioms masks_stars
#print axioms masks_faces
#print axioms masks_point

end TR31.Node
