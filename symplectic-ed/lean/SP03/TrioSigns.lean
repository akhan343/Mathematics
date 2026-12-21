module
public import SP03.TrioLinear

/-! The factorization into three signed lines fixes the two square roots up to simultaneous negation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


def Coherent (p : V ℂ) (α β : ℂ) :=
  p 0=α^2 ∧ p 1=β^2 ∧ p 2=α*β*p 3

theorem roots (h : defect p=0) : ∃ α β, Coherent p α β := by
  have x := rt_sq (p 0)
  have y := rt_sq (p 1)
  have t : p 2^2=(rt (p 0)*rt (p 1)*p 3)^2 := by
    rw [mul_pow,mul_pow,x,y]
    exact sub_eq_zero.mp h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with v|v
  · exact ⟨_,_,x.symm,y.symm,v⟩
  · exact ⟨-rt (p 0),_,by rw [neg_sq,x],y.symm,by rw [neg_mul,neg_mul,v]⟩

theorem factor_line (i : Coherent p α β) (l : Slice.Four.F a b p=0) :
    (a*b+α*β*(1-p 3^2))^2=(b*α+a*β)^2 := by
  unfold Slice.Four.F at l
  rw [i.1,i.2.1,i.2.2] at l
  linear_combination l

def coded (a : Triple ℂ) (e : Triple Bool) : Triple ℂ := fun i => eps e i*a i

theorem signed (h : ∀ i, (A i*B i+γ)^2=(B i*α+A i*β)^2) :
    ∃ e : Triple Bool, Lines (coded A e) (coded B e) α β γ := by
  have Q (i) : ∃ j : Bool, (if j then (1:ℂ) else -1)*(B i*α+A i*β)=A i*B i+γ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h i) with k|k
    · exact ⟨true,by simp [k]⟩
    · exact ⟨false,by simp [k]⟩
  choose e v using Q
  refine ⟨e,fun i => ?_⟩
  have k := v i
  cases q : e i <;> simp [coded,eps,q] at k ⊢ <;> linear_combination k

def Layout (A B : Triple ℂ) (p : V ℂ) (e : Triple Bool) (α β : ℂ) :=
  Coherent p α β ∧ Lines (coded A e) (coded B e) α β (α*β*(1-p 3^2))

theorem arrange (g : defect p=0) (l : ∀ i, Slice.Four.F (A i) (B i) p=0) :
    ∃ e : Triple Bool, ∃ α β, e 0=true ∧ Layout A B p e α β := by
  obtain ⟨α,β,c⟩ := roots g
  obtain ⟨e,v⟩ := signed (fun i => factor_line c (l i))
  cases w : e 0 with
  | true => exact ⟨e,α,β,w,c,v⟩
  | false =>
    refine ⟨fun i => !e i,-α,-β,by simp [w],⟨by rw [neg_sq,c.1],by rw [neg_sq,c.2.1],
      by rw [neg_mul_neg,c.2.2]⟩,?_⟩
    intro i
    have j := v i
    cases k : e i <;> simp [coded,eps,k] at j ⊢ <;> linear_combination j

variable {e : Triple Bool}
theorem Layout.regular (h : Free A B) (l : Layout A B p e α β) :
    α≠0 ∧ β≠0 ∧ p 3≠0 ∧ ∀ i, A i*B i+α*β*(1-p 3^2)≠0 := by
  obtain ⟨a,b,c,u⟩ := line_units (free_sign h e) l.2
  refine ⟨a,b,fun t => c (by rw [t];ring),fun i => ?_⟩
  have y := u i
  cases k : e i <;> simpa [coded,eps,k] using y

theorem Layout.unique {α' β' : ℂ} (h : Free A B) (l : Layout A B p e α β)
    (u : Layout A B q e α' β') (b : bit (p 3)=bit (q 3)) :
    p=q ∧ α=α' ∧ β=β' := by
  obtain ⟨i,j,k⟩ := line_unique (free_sign h e) l.2 u.2
  subst α' β'
  obtain ⟨a,c,_⟩ := l.regular h
  have t : p 3=q 3 := Slice.Four.decode (by linear_combination -(mul_left_cancel₀ (mul_ne_zero a c) k)) b
  refine ⟨?_,rfl,rfl⟩
  funext i
  fin_cases i
  · exact l.1.1.trans u.1.1.symm
  · exact l.1.2.1.trans u.1.2.1.symm
  · exact l.1.2.2.trans (by rw [t,← u.1.2.2]; rfl)
  · exact t

end Trio

end SP03.Series.Gauge.Plane
end

