module
public import SP03.TrioSigns

/-! Vandermonde recovery of squared amplitudes from three moments. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


variable {e : Triple Bool}
theorem ratio (g : Free A B) (k : Layout A B p e α β) (i : Fin 3)
    (h : Slice.Four.Cell (A i) (B i) p q) :
    β*p 3*q 1=(α-coded A e i)*q 0 := by
  have w := h.first
  rw [k.1.1,k.1.2.1,k.1.2.2] at w
  have v := k.2 i
  have n := (k.regular g).2.2.2 i
  have r : B i*α+A i*β≠0 := by
    intro z
    apply n
    cases u : e i <;> simp [coded,eps,u] at v <;> first
      | linear_combination z-v
      | linear_combination -z-v
  apply mul_left_cancel₀ r
  cases u : e i <;> simp only [coded,eps,u,Bool.false_eq_true,ite_false,ite_true] at v ⊢ <;>
    linear_combination w + A i*q 0*v

theorem moment_unique {l f g : Triple ℂ} (k : Function.Injective l)
    (h : ∑ i,f i = ∑ i,g i) (u : ∑ i, l i*f i = ∑ i,l i*g i)
    (v : ∑ i,l i^2*f i = ∑ i,l i^2*g i) : f=g := by
  let M : Sq 3 ℂ := of fun i => ![1,l i,l i^2]
  have n : M.det=(l 1-l 0)*(l 2-l 0)*(l 2-l 1) := by
    simp [M,det_fin_three]
    ring
  have d : M.det ≠ 0 := by
    rw [n]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (k.ne (by decide)))
      (sub_ne_zero.mpr (k.ne (by decide)))) (sub_ne_zero.mpr (k.ne (by decide)))
  apply mulVec_injective_of_isUnit (A:=Mᵀ) ((isUnit_iff_isUnit_det _).mpr
    (by rw [det_transpose,isUnit_iff_ne_zero];exact d))
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,M] <;> assumption

theorem amplitudes {v w : Fin 3 → V ℂ} {l : Triple ℂ} {c : ℂ}
    (k : Function.Injective l)
    (s : ∀ i,c*v i 1=l i*v i 0) (t : ∀ i,c*w i 1=l i*w i 0)
    (h : ∑ i,row (v i)=∑ i,row (w i)) : ∀ i,v i 0^2=w i 0^2 := by
  have u (j) := congrFun h j
  have f := u 0
  have a := u 2
  have b := u 1
  simp only [Finset.sum_apply,Slice.Four.row,cons_val_zero,cons_val_one,cons_val] at f a b
  apply congrFun (moment_unique (f:=fun i => v i 0^2) (g:=fun i => w i 0^2) k f _ _)
  · have r := congrArg (fun x => c*x) a
    simp only [Finset.mul_sum] at r
    exact (Finset.sum_congr rfl (fun i _ => show l i*v i 0^2=c*(v i 0*v i 1) by
      linear_combination -v i 0*s i)).trans
      (r.trans (Finset.sum_congr rfl fun i _ => by linear_combination w i 0*t i))
  · have r := congrArg (fun x => c^2*x) b
    simp only [Finset.mul_sum] at r
    exact (Finset.sum_congr rfl (fun i _ => show l i^2*v i 0^2=c^2*v i 1^2 by
      rw [← mul_pow,← s, mul_pow])).trans
      (r.trans (Finset.sum_congr rfl fun i _ => by rw [← mul_pow,t,mul_pow]))

end Trio

end SP03.Series.Gauge.Plane
end

