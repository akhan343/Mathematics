module
public import SP03.ThreeParallel

/-! A nonzero off-diagonal Gram block forces opposite complex structures at its two endpoints. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole


variable {m : ℕ} {Y G : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

theorem gram_parallel (g : Direction d Y) (net : Network Y) (h : G=Y*Yᵀ) (i : Fin m) (l u : Idx m) :
    G (.inl i) l * Y (.inr i) u=Y (.inl i) u * G (.inr i) l := by
  rw [h,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  linear_combination Yᵀ t l * (three_parallel g net i t u)

theorem gram_self_parallel (g : Direction d Y) (net : Network Y) (h : G=Y*Yᵀ) (i : Fin m) (l u : Idx m) :
    G (.inl i) l * G (.inr i) u=G (.inl i) u * G (.inr i) l := by
  conv_lhs => rhs; rw [h,Matrix.mul_apply]
  conv_rhs => lhs; rw [h,Matrix.mul_apply]
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  linear_combination Yᵀ t u * (gram_parallel g net h i l t)

theorem gram_diag (g : Direction d Y) (net : Network Y) (h : G=Y*Yᵀ) (l : Idx m) : G l l=0 := by
  obtain ⟨v,w⟩ := row_pair g h l
  have e := row_sym h l.swap l
  cases l with
  | inl i =>
    simp only [Sum.swap_inl] at v w e
    simpa [w,e,v] using gram_self_parallel g net h i (.inl i) (.inr i)
  | inr i =>
    simp only [Sum.swap_inr] at v w e
    simpa [w,e,v] using gram_self_parallel g net h i (.inl i) (.inr i)

theorem gram_alignment (g : Direction d Y) (net : Network Y) (h : G=Y*Yᵀ) (p : Edge G i j) :
    ∃ α : ℂ, α*α= -1 ∧ Aligned Y i α ∧ Aligned Y j (-α) := by
  obtain ⟨e,t⟩ := commute_entries (Y:=G) (row_bal g h).symm i j
  have v := gram_self_parallel g net h i (.inl j) (.inr j)
  rw [← e,t] at v
  let x := G (.inl i) (.inl j)
  let y := G (.inl i) (.inr j)
  have n : x≠0 := by
    intro a
    have b : y=0 := by simpa [show G (.inl i) (.inl j)=0 from a] using v.symm
    obtain ⟨s,l,rfl,u⟩ := p
    dsimp [x] at a
    dsimp [y] at b
    cases s <;> cases l <;> simp [halfIdx,signIndex] at e t a b u <;> simp [← e,t,a,b] at u
  refine ⟨-y/x,?_,fun l => ?_,fun l => ?_⟩
  · rw [div_mul_div_comm,div_eq_iff (mul_ne_zero n n)]
    dsimp [x,y]
    linear_combination v
  · rw [div_mul_eq_mul_div,eq_div_iff n]
    have k := gram_parallel g net h i (.inl j) l
    rw [t] at k
    dsimp [x,y]
    linear_combination k
  · rw [← neg_div,neg_neg,div_mul_eq_mul_div,eq_div_iff n]
    have k := gram_parallel g net h j (.inl i) l
    rw [row_sym h (.inl j) (.inl i),row_sym h (.inr j) (.inl i)] at k
    dsimp [x,y]
    linear_combination k

end Pole

end SP03.Series.Gauge.Plane
end
