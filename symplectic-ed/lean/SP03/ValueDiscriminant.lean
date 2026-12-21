module
public import SP03.ValueSlope

/-! The second weighted count is the exact valuation of the
discriminant of the monic, scaled distance polynomial. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Polynomial HahnSeries
variable {m : ℕ} {U : ComplexMat m}

theorem discr_split {ι : Type} [Fintype ι] {p : Polynomial F}
    (mon : p.Monic) (deg : 0 < p.natDegree) (v : ι → F)
    (e : p=valueProduct v) :
    (-1)^(p.natDegree*(p.natDegree-1)/2)*p.discr =
      ∏ i, (derivative p).eval (v i) := by
  have := algebraically_closed
  have t := resultant_deriv (natDegree_pos_iff_degree_pos.mp deg)
  have r : p.roots=Finset.univ.val.map v := by
    rw [e]
    have k := roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
    rw [Multiset.map_map] at k
    exact k
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le p) (IsAlgClosed.splits _),
    mon.leadingCoeff,one_pow,one_mul,mul_one,r,Multiset.map_map] at t
  exact t.symm

def collisionCount (m : ℕ) :=
  ∑ r : Fin (m+1), centreCount m r.val * 2^(m-r.val) * (2^(m-r.val)-1)

theorem collision_sum (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2)
    (b : Indexing U) (e : Tree m ≃ Branches U)
    (l : ∀ i, limit (e i).val=centreOf b i) :
    (∑ i, ((derivative (blowup φ)).eval (scaledValue (e i))).order) =
      (collisionCount m : ℚ) := by
  rw [collisionCount,Nat.cast_sum,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  let N := 2^(m-r.val)
  calc
    _ = ∑ _ : Fin (centreCount m r.val) × Fin (2^(m-r.val)), ((N-1:ℕ):ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have w : (limit (e ⟨r,j⟩).val).rank=r.val := (congrArg Matrix.rank (l ⟨r,j⟩)).trans
        (b r j.1).property.2
      rw [(slope_at a φ g e _).2,w]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
        nsmul_eq_mul,← Nat.cast_mul]

theorem discriminant_order (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2) :
    (blowup φ).discr ≠ 0 ∧ (blowup φ).discr.order=(collisionCount m : ℚ) := by
  let b : Indexing U := fun r => (centre_spec a r.val).some.symm
  obtain ⟨e,u⟩ := enumerate_tree a b
  have pos : 0 < (blowup φ).natDegree := by
    rw [blowup_degree,← eliminant_degree]; exact (eliminant_irreducible m).natDegree_pos
  have t := discr_split (blowup_monic φ) pos _ (blowup_split a φ g e)
  let f (i) := (derivative (blowup φ)).eval (scaledValue (e i))
  have n : ∀ i ∈ Finset.univ, f i ≠ 0 := fun i _ => (slope_at a φ g e i).1
  have w : (blowup φ).discr ≠ 0 := by
    intro z
    rw [z,mul_zero] at t
    exact Finset.prod_ne_zero_iff.mpr n t.symm
  refine ⟨w,?_⟩
  have h := congrArg HahnSeries.order t
  rw [order_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w,order_pow,order_neg,order_one,
    smul_zero,zero_add,order_product _ f n] at h
  exact h.trans (collision_sum a φ g b e u)

theorem collision_two : collisionCount 2=20 := by
  norm_num [collisionCount,Fin.sum_univ_succ,(end_counts 2).1,(end_counts 2).2]

theorem collision_four :
    collisionCount 4=688+12*centreCount 4 2+2*centreCount 4 3 := by
  norm_num [collisionCount,Fin.sum_univ_succ,(end_counts 4).1,(end_counts 4).2]
  ring

theorem collision_four_iff :
    collisionCount 4=20560 ↔ 6*centreCount 4 2+centreCount 4 3=9936 := by
  rw [collision_four]
  omega

end SP03.Series
end
