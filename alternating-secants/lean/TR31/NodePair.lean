module
public import TR31.NodeAxis

/-! # Coordinate masks of two stars sharing a common facet -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit exteriorPower
open Module (finrank)
open Binary (support masks)
open Transfer (V)
variable {p n k : ℕ}

def wingBase (k : ℕ) (b : Bool) :=
  if b then full k ||| 2^(k+1) else full (k+1)

def wing (k n : ℕ) (b : Bool) :=
  full (k+2) :: (List.range (n-(k+2))).map fun j => wingBase k b ||| 2^(k+2+j)

lemma wing_member (k : ℕ) (b : Bool) (i : Fin n) :
    i ∈ support n (wingBase k b) ↔ i.val < k ∨ i.val = k+b.toNat := by
  cases b
  · rw [wingBase,ite_eq_right (by decide),center_mem]; simp; omega
  · rw [wingBase,ite_eq_left rfl]
    simp [support,Nat.testBit_or,Nat.testBit_two_pow]
    have he := center_mem k i
    simp [support] at he
    rw [he]
    tauto

lemma wing_extends (k n : ℕ) (b : Bool) :
    Binary.Extends (wing k n b) (support n (wingBase k b)) := by
  intro j hj
  rw [wing_member] at hj
  by_cases hh : j.val < k+2
  · refine ⟨_,List.mem_cons_self,?_⟩
    ext i
    rw [center_mem,Finset.mem_insert,wing_member,Fin.ext_iff]
    cases b <;> simp at * <;> omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
    refine ⟨_,List.mem_cons_of_mem _ ?_,support_extend (wingBase k b) j⟩
    exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),by rw [hd]⟩

lemma pair_wings {x : ℕ} (hx : x ∈ pair (k+2) n) :
    x ∈ wing k n false ∨ x ∈ wing k n true := by
  simp only [pair,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|⟨i,hi,rfl|rfl⟩
  · exact Or.inl List.mem_cons_self
  · exact Or.inl (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=fun j =>
      wingBase k false ||| 2^(k+2+j)) hi))
  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=fun j =>
      wingBase k true ||| 2^(k+2+j)) hi))

lemma wing_star (hk : k+2 ≤ n) (b : Bool) (f : Fin (k+1) → Fin n)
    (hi : Function.Injective f)
    (hf : ∀ i, (∃ j, f j=i) ↔ i.val < k ∨ i.val=k+b.toNat) :
    masks (k+2) n (wing k n b) =
      Transfer.star (Pi.basisFun ℂ _ ∘ f) := by
  have hh (i) : (∃ j, f j=i) ↔ i ∈ support n (wingBase k b) :=
    (hf i).trans (wing_member _ _ _).symm
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le ((wing_extends k n b).subspace hh)
  rw [Transfer.star_rank ((Pi.basisFun ℂ _).linearIndependent.comp f hi)]
  apply (Binary.finrank_masks_le_card _ _ _).trans
  apply (List.toFinset_card_le _).trans
  simp [wing]; omega

lemma wing_face (hn : n=k+2+(p+1)) (b : Bool) (f : Fin (p+2) → Fin n)
    (hi : Function.Injective f)
    (hf : ∀ i, (∃ j, f j=i) ↔ k ≤ i.val ∧ i.val≠k+b.toNat) :
    masks (p+1) n (Binary.complement n (wing k n b)) =
      Transfer.faces (Pi.basisFun ℂ _ ∘ f) := by
  have hh (i) : (∃ j, f j=i) ↔ i ∉ support n (wingBase k b) := by
    rw [hf,wing_member]; omega
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le ((wing_extends k n b).face_subspace hi hh)
  rw [Transfer.faces_rank ((Pi.basisFun ℂ _).linearIndependent.comp f hi)]
  apply (Binary.finrank_masks_le_card _ _ _).trans
  apply (List.toFinset_card_le _).trans
  simp [wing,Binary.complement]; omega

lemma basis_cons {m : ℕ} (x : Fin n) (f : Fin m → Fin n) :
    Pi.basisFun ℂ _ ∘ Fin.cons x f = Fin.cons (Pi.basisFun ℂ _ x) (Pi.basisFun ℂ _ ∘ f) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem pair_geometry (hn : k+3 ≤ n) :
    ∃ (z x y : V n) (u : Fin k → V n),
      LinearIndependent ℂ (Fin.cons z (Fin.cons x (Fin.cons y u))) ∧
      masks (k+2) n (pair (k+2) n) ≤
        Transfer.star (Fin.cons x u) ⊔ Transfer.star (Fin.cons y u) := by
  let f (i : Fin k) : Fin n := ⟨i.val,by omega⟩
  let a (b : Bool) : Fin n := ⟨k+b.toNat,by cases b <;> simp <;> omega⟩
  let c : Fin n := ⟨k+2,by omega⟩
  let E := Pi.basisFun ℂ (Fin n)
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun w : Fin n => w.val) h)
  have hfi (i : Fin n) : (∃ j, f j=i) ↔ i.val < k := by
    constructor
    · rintro ⟨j,rfl⟩; exact j.isLt
    · exact fun h => ⟨⟨i.val,h⟩,rfl⟩
  have ha (b : Bool) : Function.Injective (Fin.cons (a b) f) := by
    apply Fin.cons_injective_of_injective _ hf
    rw [Set.mem_range, hfi]
    simp [a]
  have hi : Function.Injective (Fin.cons c (Fin.cons (a false) (Fin.cons (a true) f))) := by
    apply Fin.cons_injective_of_injective
    · rw [Fin.range_cons,Fin.range_cons,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_range,hfi]
      simp [a,c,Fin.ext_iff]
    · apply Fin.cons_injective_of_injective _ (ha true)
      rw [Fin.range_cons,Set.mem_insert_iff,Set.mem_range,hfi]
      simp [a,Fin.ext_iff]
  have he (b : Bool) : masks (k+2) n (wing k n b) =
      Transfer.star (Fin.cons (E (a b)) (E ∘ f)) := by
    rw [wing_star (by omega) _ _ (ha b),basis_cons]
    intro i
    rw [Fin.exists_fin_succ,Fin.cons_zero]
    simp only [Fin.cons_succ,hfi]
    rw [Fin.ext_iff]
    dsimp only [a]
    omega
  refine ⟨E c,E (a false),E (a true),E ∘ f,?_,?_⟩
  · have hi' := E.linearIndependent.comp _ hi
    simp only [E,basis_cons] at hi' ⊢
    exact hi'
  · rw [← he,← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,I,hI,rfl⟩
    rcases pair_wings hx with hx|hx
    · exact Submodule.mem_sup_left (Binary.mem_masks hx hI)
    · exact Submodule.mem_sup_right (Binary.mem_masks hx hI)

theorem copair_geometry (hn : p+3 ≤ n) :
    ∃ (x y : V n) (u : Fin (p+1) → V n),
      LinearIndependent ℂ (Fin.cons x u) ∧ LinearIndependent ℂ (Fin.cons y u) ∧
      masks (p+1) n (copair (p+1) n) ≤
        Transfer.faces (Fin.cons x u) ⊔ Transfer.faces (Fin.cons y u) := by
  let k := n-(p+3)
  have he : n=k+2+(p+1) := by dsimp [k]; omega
  let f (i : Fin (p+1)) : Fin n := ⟨k+2+i.val,by omega⟩
  let a (b : Bool) : Fin n := ⟨k+(!b).toNat,by cases b <;> simp <;> omega⟩
  let E := Pi.basisFun ℂ (Fin n)
  have hf : Function.Injective f := by
    intro i j h
    have : k+2+i.val = k+2+j.val := congrArg Fin.val h
    omega
  have hfi (i : Fin n) : (∃ j, f j=i) ↔ k+2 ≤ i.val := by
    constructor
    · rintro ⟨j,rfl⟩; simp [f]
    · exact fun h => ⟨⟨i.val-(k+2),by omega⟩,Fin.ext (by simp [f,Nat.add_sub_of_le h])⟩
  have ha (b : Bool) : Function.Injective (Fin.cons (a b) f) := by
    apply Fin.cons_injective_of_injective _ hf
    rw [Set.mem_range,hfi]
    cases b <;> simp [a]
  have hx (b : Bool) : masks (p+1) n (Binary.complement n (wing k n b)) =
      Transfer.faces (Fin.cons (E (a b)) (E ∘ f)) := by
    rw [wing_face he _ _ (ha b),basis_cons]
    intro i
    rw [Fin.exists_fin_succ,Fin.cons_zero]
    simp only [Fin.cons_succ,hfi]
    rw [Fin.ext_iff]
    dsimp only [a]
    cases b <;> simp <;> omega
  have hi (b : Bool) : LinearIndependent ℂ (Fin.cons (E (a b)) (E ∘ f)) := by
    rw [← basis_cons]
    exact E.linearIndependent.comp _ (ha b)
  refine ⟨E (a false),E (a true),E ∘ f,hi false,hi true,?_⟩
  rw [← hx,← hx,copair,Binary.masks_reverse,show n-(p+1)=k+2 by omega]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,I,hI,rfl⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rcases pair_wings hx with hx|hx
  · exact Submodule.mem_sup_left (Binary.mem_masks (List.mem_map_of_mem hx) hI)
  · exact Submodule.mem_sup_right (Binary.mem_masks (List.mem_map_of_mem hx) hI)

#print axioms pair_geometry
#print axioms copair_geometry
end TR31.Node
