module
public import TR31.OpeningSpec

/-! Coordinate factors for the two heads and the single-axis displacement. -/
@[expose] public section
noncomputable section
namespace TR31.Opening
open exteriorPower
open Transfer (V inc e tail inside forget front)
open Node (full)
open Binary (support masks wedgeBasis)

variable {p n a x : ℕ}

abbrev axes (n : ℕ) := Pi.basisFun ℂ (Fin n)
abbrev order (I : Rows p n) := Set.powersetCard.ofFinEmbEquiv.symm I

theorem bit {I : Rows p n} (hI : I.val = support n x) (j : Fin p) :
    x.testBit (order I j).val := by
  have h : order I j ∈ I.val :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).mp ⟨j,rfl⟩
  simpa [hI,support] using h

theorem within_bits (h : within x a) {i : ℕ} (hx : x.testBit i) : a.testBit i := by
  rw [within,beq_iff_eq] at h
  have he := congrArg (fun z => Nat.testBit z i) h
  simpa [Nat.testBit_and,hx] using he

private theorem missing (h : near x a) {i : ℕ}
    (hx : x.testBit i) (ha : ¬a.testBit i) :
    i = (x ^^^ (x &&& a)).log2 := by
  let m := x ^^^ (x &&& a)
  have hm : m.testBit i := by simp [m,Nat.testBit_xor,Nat.testBit_and,hx,ha]
  have h' : m = 0 ∨ m = 2^m.log2 := by simpa [near,m] using h
  rcases h' with he|he
  · simp [he] at hm
  · have h₁ := congrArg (fun z => Nat.testBit z i) he
    simpa [hm,Nat.testBit_two_pow,eq_comm] using h₁

theorem near_bits {I : Rows p n} (hp : 0 < p) (hI : I.val = support n x)
    (h : near x a) :
    ∃ l : Fin p, ∀ j : Fin p, j ≠ l → a.testBit (order I j).val := by
  by_cases ht : ∀ j, a.testBit (order I j).val
  · exact ⟨⟨0,hp⟩,fun j _ => ht j⟩
  push Not at ht
  obtain ⟨l,hl⟩ := ht
  refine ⟨l,fun j hj => ?_⟩
  by_contra hk
  exact hj ((order I).injective (Fin.ext
    ((missing h (bit hI j) hk).trans (missing h (bit hI l) hl).symm)))

def Covers (f : Fin p → Fin n) (a : ℕ) : Prop :=
  ∀ i : Fin n, a.testBit i.val → ∃ j, f j = i

theorem supported (h : (support n a).card = p) :
    ∃ f : Fin p → Fin n, Covers f a ∧ LinearIndependent ℂ (axes n ∘ f) := by
  let I : Rows p n := ⟨support n a,h⟩
  refine ⟨order I,?_,(axes n).linearIndependent.comp _ (order I).injective⟩
  intro i hi
  apply (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i).mpr
  change i ∈ support n a
  simp [support,hi]

theorem tangent_mask {f : Fin p → Fin n} (hf : Covers f a) (hp : 0 < p)
    {I : Rows p n} (hI : I.val = support n x) (h : near x a) :
    wedgeBasis p n I ∈ wedgeTangent ℂ (axes n ∘ f) := by
  obtain ⟨l,hl⟩ := near_bits hp hI h
  unfold wedgeBasis
  rw [basis_apply]
  change ιMulti ℂ p (axes n ∘ order I) ∈ _
  apply mem_wedgeTangent_of_almost _ _ l
  intro j hj
  obtain ⟨i,hi⟩ := hf _ (hl j hj)
  exact Submodule.subset_span ⟨i,congrArg (axes n) hi⟩

theorem masks_near {f : Fin p → Fin n} (hf : Covers f a) (hp : 0 < p)
    {g : List ℕ} (h : ∀ x ∈ g, near x a) :
    masks p n g ≤ wedgeTangent ℂ (axes n ∘ f) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,I,hI,rfl⟩
  exact tangent_mask hf hp hI (h x hx)

theorem heads (hp : 3 ≤ p) (hn : p+2 ≤ n) :
    (∃ f : Fin p → Fin n, Covers f (full p)) ∧
    (∃ g : Fin p → Fin n, Covers g (other p)) := by
  constructor
  · refine ⟨Fin.castLE (by omega),?_⟩
    intro i hi
    simp only [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
    exact ⟨⟨i,hi⟩,rfl⟩
  · let g : Fin p → Fin n := fun j => ⟨if j.val < p-2 then j.val else j.val+2,by
      split <;> omega⟩
    refine ⟨g,?_⟩
    intro i hi
    simp only [other,full,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at hi
    by_cases h : i.val < p-2
    · refine ⟨⟨i,by omega⟩,?_⟩
      apply Fin.ext
      simp [g,h]
    · refine ⟨⟨i.val-2,by omega⟩,?_⟩
      apply Fin.ext
      simp only [g]
      split <;> omega

end TR31.Opening
