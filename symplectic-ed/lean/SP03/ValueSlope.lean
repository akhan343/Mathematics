module
public import SP03.PriceOrder

/-! Order of the univariate derivative at a branch. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Polynomial
variable {m : ℕ} {U : ComplexMat m}

open Classical in
theorem same_card (a : AlgebraicIndependent ℚ (flat U))
    (e : Tree m ≃ Branches U) (i : Tree m) :
    (Finset.univ.filter fun j => limit (e i).val=limit (e j).val).card =
      2^(m-(limit (e i).val).rank) := by
  let Z := limit (e i).val
  let p (j : Tree m) := Z=limit (e j).val
  let q (x : Branches U) := Z=limit x.val
  let d : {j // p j} ≃ {x // q x} := Equiv.subtypeEquiv e fun _ => Iff.rfl
  let f : {x // q x} ≃ Above U Z :=
    { toFun := fun x => ⟨_,x.val.property,x.property.symm⟩
      invFun := fun y => ⟨⟨y.val,y.property.1⟩,y.property.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := d.trans f
  obtain ⟨b⟩ := lifts_exact a (central_at a (e i).property)
  have w := Fintype.card_congr (g.trans b)
  rwa [Fintype.card_fin,Fintype.card_subtype] at w

theorem blowup_split (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2)
    (e : Tree m ≃ Branches U) :
    blowup φ = valueProduct (fun i => scaledValue (e i)) :=
  split_values (blowup_monic φ) _ ((price_inj a).comp e.injective)
    ((blowup_degree φ).trans (tree_card m).symm)
    (fun i => blowup_root φ g (e i).property)

theorem slope_at (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2)
    (e : Tree m ≃ Branches U) (i : Tree m) :
    (derivative (blowup φ)).eval (scaledValue (e i)) ≠ 0 ∧
    ((derivative (blowup φ)).eval (scaledValue (e i))).order =
      ((2^(m-(limit (e i).val).rank)-1:ℕ) : ℚ) := by
  classical
  let v := fun j => scaledValue (e j)
  let s := Finset.univ.erase i
  have n (j) (h : j ∈ s) : i ≠ j := Ne.symm (Finset.mem_erase.mp h).1
  have ne (j) (h : j ∈ s) : v i-v j ≠ 0 :=
    sub_ne_zero.mpr (((price_inj a).comp e.injective).ne (n j h))
  rw [blowup_split a φ g e]
  change (derivative (valueProduct v)).eval (v i) ≠ 0 ∧
    ((derivative (valueProduct v)).eval (v i)).order=_
  rw [derivative_at_value]
  refine ⟨Finset.prod_ne_zero_iff.mpr ne,?_⟩
  rw [order_product _ _ ne]
  let p := fun j => limit (e i).val=limit (e j).val
  calc
    _ = ∑ j ∈ s, if p j then (1:ℚ) else 0 := Finset.sum_congr rfl fun j h =>
      price_order a (e.injective.ne (n j h))
    _ = _ := by
      have u : i ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      unfold s
      rw [Finset.sum_boole,Finset.filter_erase,Finset.card_erase_of_mem u]
      exact congrArg (fun x : ℕ => ((x-1:ℕ):ℚ)) (same_card a e i)

theorem slope_formula (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2)
    (x : Branches U) :
    ((derivative (blowup φ)).eval (scaledValue x)).order =
      ((2^(m-(limit x.val).rank)-1:ℕ) : ℚ) := by
  let b : Indexing U := fun r => (centre_spec a r.val).some.symm
  obtain ⟨e,_⟩ := enumerate_tree a b
  obtain ⟨i,rfl⟩ := e.surjective x
  exact (slope_at a φ g e i).2

end SP03.Series
end
