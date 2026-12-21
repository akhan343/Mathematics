module
public import SP03.TrioRecord

/-! Excluding simultaneous Gram singularity and treating a singular frame by transposition. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}

variable {X Y : ComplexMat 3} {P Q E H : Frame 3 ℂ} {K L : Sq 2 ℂ}
variable {l : Fin 2 → ℂ}


theorem tr_hits (g : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (h : ∀ i, Hits X i) : ∀ i, Hits Xᵀ i := by
  let S := supportOf Xᵀ
  let f := reindex S rfl
  have a : central (diagonal d) Xᵀ := ⟨by simpa using c.2,by simpa using c.1⟩
  have k := on_both f a (distinct_data g).1
    (proj_support f fun i v => (ran_reindex S rfl i).mpr ((in_support Xᵀ i).mpr v))
  have l := congrArg Matrix.transpose k
  rw [extend_tr,transpose_transpose] at l
  intro i
  apply (in_support Xᵀ i).mp
  apply (ran_reindex S rfl i).mp
  exact no_other f (Y:=(restrictTo f Xᵀ)ᵀ) (by rw [l];exact h i)

theorem tr_unit (w : X=P*Qᵀ) (b : Eᵀ*P=1) (q : Hᵀ*Q=1)
    (h : Slice.Four.Admissible Xᵀ) : IsUnit (Pᵀ*P).det := by
  obtain ⟨M,N,c,a⟩ := h
  have e : P=N*(Mᵀ*H) := by
    have u := congrArg (fun Z => Zᵀ*H) a.prod
    rw [transpose_transpose,w,transpose_mul,transpose_transpose,Matrix.mul_assoc,back_pair q,
      Matrix.mul_one,Matrix.mul_assoc] at u
    exact u
  rw [e,← Matrix.mul_assoc] at b
  have y := congrArg Matrix.det b
  rw [det_mul,det_one] at y
  have v := isUnit_of_mul_isUnit_right (show IsUnit (_ * (Mᵀ*H).det) from y ▸ isUnit_one)
  rw [e,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Nᵀ,a.gram,det_mul,det_mul,det_transpose]
  exact v.mul (a.reg.mul v)

theorem not_both (g : AlgebraicIndependent ℚ d) (h : ∀ i, Hits X i)
    (w : X=P*Qᵀ) (b : Forces d P Q s t)
    (tr : u+v=(Qᵀ*Q*(Pᵀ*P)).trace) (det : u*v=(Qᵀ*Q*(Pᵀ*P)).det)
    (k : (Qᵀ*Q).det=0) (l : (Pᵀ*P).det=0) : False := by
  let α := rt u
  let β := rt v
  have y : α^2=u := rt_sq _
  have z : β^2=v := rt_sq _
  have m : α*β=0 := by
    have i : (α*β)^2=0 := by rw [mul_pow,y,z,det,det_mul,k,zero_mul]
    exact sq_eq_zero_iff.mp i
  have j (i : Fin 3) : ∃ r : Bool, evalCell (d (signIndex i r)) (d (signIndex i r).swap)
      u v (s*t) (s^2*t^2)=0 := by
    obtain ⟨r,a,n⟩ := h i
    have e : P (signIndex i r) 0≠0 ∨ P (signIndex i r) 1≠0 := by
      by_contra! a'
      exact n (by rw [w,Matrix.mul_apply,Fin.sum_univ_two,a'.1,a'.2]; ring)
    have x := row_condition g _ (by simp) (by simp) tr det b.1 b.2 e
    simp only [pairRow,k,l,zero_sub,neg_mul_neg,Sum.swap_swap] at x
    rcases x with p|p
    · exact ⟨r,p⟩
    · exact ⟨!r,by cases r <;> exact p⟩
  choose o a using j
  have p (i) : (north d o i*south d o i + -(s*t))^2 =
      (south d o i*α+north d o i*β)^2 := by
    have r := a i
    unfold evalCell at r
    unfold north south pick
    linear_combination r-d (signIndex i (o i)).swap^2*y-d (signIndex i (o i))^2*z-
      2*d (signIndex i (o i))*d (signIndex i (o i)).swap*m
  obtain ⟨e,n⟩ := signed p
  obtain ⟨i,q,_⟩ := line_units (free_sign (free_orient g o) e) n
  exact mul_ne_zero i q m

end Trio

end SP03.Series.Gauge.Plane
end

