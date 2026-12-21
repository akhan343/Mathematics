module
public import SP03.AlgBridgeDirection

/-! Two conics of skew square-zero matrices of order four. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole

variable {x y z u v w t : ℂ}

private theorem parallel (p : x^2=u^2) (q : y^2=v^2) (r : z^2=w^2)
    (a : x*v=y*u) (b : x*w=z*u) (c : y*w=z*v) :
    ∃ t : ℂ, t^2=1 ∧ u=t*x ∧ v=t*y ∧ w=t*z := by
  have sign {i j : ℂ} (h : i^2=j^2) : ∃ s : ℂ, s^2=1 ∧ j=s*i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h|h
    · exact ⟨1,by simp,by simpa⟩
    · exact ⟨-1,by simp,by simpa⟩
  by_cases k : x=0
  · have ku : u=0 := by simpa [k] using p.symm
    by_cases l : y=0
    · have lv : v=0 := by simpa [l] using q.symm
      obtain ⟨s,h,f⟩ := sign r
      exact ⟨s,h,by simp [k,ku],by simp [l,lv],f⟩
    obtain ⟨s,h,f⟩ := sign q
    exact ⟨s,h,by simp [k,ku],f,mul_left_cancel₀ l (show y*w=y*(s*z) by rw [c,f]; ring)⟩
  obtain ⟨s,h,f⟩ := sign p
  exact ⟨s,h,f,mul_left_cancel₀ k (show x*v=x*(s*y) by rw [a,f]; ring),
    mul_left_cancel₀ k (show x*w=x*(s*z) by rw [b,f]; ring)⟩

def six (x y z u v w : ℂ) : Block 4 :=
  !![0,x,y,z; -x,0,w,-v; -y,-w,0,u; -z,v,-u,0]

def blade (t x y z : ℂ) : Block 4 := six x y z (t*x) (t*y) (t*z)

theorem six_of_skew {A : Block 4} (s : Aᵀ= -A) :
    A=six (A 0 1) (A 0 2) (A 0 3) (A 2 3) (A 3 1) (A 1 2) := by
  have h (i j : Fin 4) : A j i= -A i j := congrArg (fun M => M i j) s
  have k (i : Fin 4) : A i i=0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (h i i))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [six,k,h 0 1,h 0 2,h 0 3,h 2 3,h 3 1,h 1 2]

private theorem six_null (h : six x y z u v w * six x y z u v w=0) :
    x^2+y^2+z^2=0 ∧ ∃ t : ℂ, t^2=1 ∧ u=t*x ∧ v=t*y ∧ w=t*z := by
  have f (i j : Fin 4) := congrArg (fun (A : Block 4) => A i j) h
  have a := f 0 0; have b := f 1 1; have c := f 2 2; have d := f 3 3
  have p := f 0 3; have q := f 0 2; have r := f 0 1
  simp [Matrix.mul_apply,Fin.sum_univ_succ,six] at a b c d p q r
  constructor
  · linear_combination -a
  apply parallel
  · linear_combination (-a-b+c+d)/2
  · linear_combination (-a+b-c+d)/2
  · linear_combination (-a+b+c-d)/2
  · linear_combination -p
  · linear_combination q
  · linear_combination -r

theorem blade_skew (t x y z : ℂ) : (blade t x y z)ᵀ= -(blade t x y z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blade,six]

theorem blade_null (s : t^2=1) (c : x^2+y^2+z^2=0) :
    blade t x y z*blade t x y z=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,blade,six] <;>
    ring_nf <;> (try simp [s]) <;> linear_combination -c

theorem conic_iff {A : Block 4} :
    (Aᵀ= -A ∧ A*A=0) ↔ ∃ t x y z : ℂ, t^2=1 ∧ x^2+y^2+z^2=0 ∧ A=blade t x y z := by
  constructor
  · rintro ⟨s,r⟩
    have k := six_of_skew s
    rw [k] at r
    obtain ⟨c,t,h,u,v,w⟩ := six_null r
    refine ⟨t,_,_,_,h,c,?_⟩
    rw [blade,← u,← v,← w]
    exact k
  rintro ⟨t,x,y,z,s,c,rfl⟩
  exact ⟨blade_skew t x y z,blade_null s c⟩

theorem blade_nonzero :
    blade t x y z≠0 ↔ x≠0 ∨ y≠0 ∨ z≠0 := by
  constructor
  · intro n
    by_contra! h
    apply n
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blade,six,h.1,h.2.1,h.2.2]
  intro h e
  rcases h with h|h|h
  · exact h (congrArg (fun A => A 0 1) e)
  · exact h (congrArg (fun A => A 0 2) e)
  · exact h (congrArg (fun A => A 0 3) e)

theorem blade_inj (h : x≠0 ∨ y≠0 ∨ z≠0) {s : ℂ}
    (a : blade t x y z=blade s u v w) : t=s ∧ x=u ∧ y=v ∧ z=w := by
  have p : x=u := congrArg (fun A => A 0 1) a
  have q : y=v := congrArg (fun A => A 0 2) a
  have r : z=w := congrArg (fun A => A 0 3) a
  refine ⟨?_,p,q,r⟩
  subst u v w
  rcases h with h|h|h
  · exact mul_right_cancel₀ h (congrArg (fun A => A 2 3) a)
  · exact mul_right_cancel₀ h (congrArg (fun A => A 3 1) a)
  · exact mul_right_cancel₀ h (congrArg (fun A => A 1 2) a)

end SP03.Series.AlgBridge
end

