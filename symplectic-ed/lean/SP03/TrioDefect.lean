module
public import SP03.TrioRows

/-! The two skew multipliers cannot vary independently on a three-pair support. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


theorem gradient_singular {A B c : Triple ℂ} (g : Free A B)
    (h : ∑ i, c i • gradient (A i) (B i) p = goal ℂ) :
    defect p=0 := by
  have k (j) := congrFun h j
  have x := k 0
  have y := k 1
  have z := k 2
  have w := k 3
  simp [Finset.sum_apply,Fin.sum_univ_succ,goal,gradient] at x y z w
  by_contra n
  have l : c 0+c 1+c 2=0 := by
    apply (mul_eq_zero.mp (show defect p*(c 0+c 1+c 2)=0 from ?_)).resolve_left n
    unfold defect
    linear_combination p 2*z-p 3*w
  have v : A 0*B 0*c 0 + A 1*B 1*c 1 + A 2*B 2*c 2=0 := by
    apply (mul_eq_zero.mp (show defect p*_=0 from ?_)).resolve_left n
    unfold defect
    linear_combination p 2*(1-p 3^2)*w-p 3*(p 0*p 1-p 2^2)*z
  have t : c=0 := by
    apply mulVec_injective_of_isUnit (A:=(testMatrix A B)ᵀ)
      ((isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr (test_nonsingular g)))
    rw [mulVec_zero]
    funext j
    fin_cases j <;> simp [testMatrix,mulVec,dotProduct,Fin.sum_univ_succ]
    · linear_combination l
    · linear_combination v
    · linear_combination x-y+(p 0-p 1)*(1-p 3^2)*l
  simp [t] at x

theorem disjoint (g : AlgebraicIndependent ℚ d) (h : Slice.Four.Valid d p r)
    (n : p 0≠p 1) (i : Idx 3) (k : r i≠0) : r i.swap=0 := by
  have f (j : Idx 3) (c : r j≠0) : Slice.Four.F (d j) (d j.swap) p=0 := by
    by_contra t
    exact c ((h.1 j).zero (isUnit_iff_ne_zero.mpr t))
  by_contra m
  have u := f i k
  have v := f i.swap m
  simp only [Slice.Four.F,Sum.swap_swap] at u v
  have t : d i*d i≠d i.swap*d i.swap := fun l => Pole.other_ne i ((distinct_data g).2.1 l)
  apply mul_ne_zero (sub_ne_zero.mpr n) (sub_ne_zero.mpr t)
  linear_combination u-v

theorem oriented_sum (h : ∀ i, r (pick o i).swap=0) :
    Slice.Four.Forms r=∑ i, row (r (pick o i)) := by
  unfold Slice.Four.Forms
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have u := h i
  cases w : o i <;> simp [pick,signIndex,w] at u ⊢ <;>
    simp [u,Slice.Four.row_zero]

theorem on_three (g : AlgebraicIndependent ℚ d) (h : Slice.Four.Valid d p r)
    (n : p 0≠p 1) : defect p=0 := by
  have b (i : Fin 3) : ∃ j : Bool, r (signIndex i j).swap=0 := by
    by_cases v : r (.inl i)=0
    · exact ⟨false,v⟩
    exact ⟨true,disjoint g h n (.inl i) v⟩
  choose o l using b
  by_contra k
  have nz := (distinct_data g).1
  choose c u using fun i => cell_gradient (h.1 (pick o i)) (nz _) (nz _) k
  apply k
  apply gradient_singular (p:=p) (c:=c) (free_orient g o)
  rw [← h.2,oriented_sum (o:=o) l]
  exact Finset.sum_congr rfl fun i _ => (u i).symm

end Trio

end SP03.Series.Gauge.Plane
end

