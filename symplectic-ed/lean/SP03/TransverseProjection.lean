module
public import SP03.EndStrata
public import Mathlib.LinearAlgebra.Trace

/-! Compression to the symplectic subquotient ker H / im H♯. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {H C P Q V D A B : ComplexMat m}

structure Infinitesimal (H D : ComplexMat m) : Prop where
  left : sharp D*H + sharp H*D=0
  right : D*sharp H + H*sharp D=0

structure Cut (H P : ComplexMat m) : Prop where
  self : sharp P=P
  sq : P*P=P
  zero : H*P=0
  insert : ∀ A B : ComplexMat m, A*sharp H=0 → H*B=0 → A*P*B = A*B
  keep : ∀ D V, Infinitesimal H D → Normal H V →
    (P*(sharp D * V)).trace = (sharp D * V).trace

theorem Cut.reverse (h : Cut H P) : P * sharp H = 0 := by
  simpa only [sharp_mul,h.self,sharp_zero] using congrArg sharp h.zero

theorem trace_off {A B : ComplexMat m} (h : sharp A = -A) (g : sharp B = B)
    (C : ComplexMat m) : (C * A * sharp C * B).trace = 0 := by
  rw [trace_mul_comm]
  apply trace_perp g
  rw [sharp_mul,sharp_mul,sharp_sharp,h,neg_mul,mul_neg,Matrix.mul_assoc]

theorem keep_trace (e : H*C*H = H) (w : sharp H*H=0)
    (h : Infinitesimal H D) (n : Normal H V) :
    ((sharp (1-C*H) * (1-C*H)) * (sharp D * V)).trace = (sharp D * V).trace := by
  have r : ((C*H)*(sharp D * V)).trace = 0 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc H,eq_neg_of_add_eq_zero_right h.right,
      neg_mul,mul_neg,trace_neg,neg_eq_zero]
    have b := trace_off (show sharp (D * sharp H) = -(D * sharp H) by
        rw [sharp_mul,sharp_sharp,eq_neg_of_add_eq_zero_right h.right])
      (show sharp (sharp H * V) = sharp H * V by rw [sharp_mul,sharp_sharp,← n.left]) C
    have j : sharp H * sharp C * sharp H = sharp H := by
      simpa only [sharp_mul,Matrix.mul_assoc] using congrArg sharp e
    have k : sharp H*(sharp C*(sharp H*V)) = sharp H*V := by
      rw [← Matrix.mul_assoc (sharp C),← Matrix.mul_assoc,← Matrix.mul_assoc,j]
    simpa only [Matrix.mul_assoc,k] using b
  have l : (sharp (C*H)*(sharp D * V)).trace = 0 := by
    have b := trace_off (show sharp (sharp D * H) = -(sharp D * H) by
        rw [sharp_mul,sharp_sharp,eq_neg_of_add_eq_zero_right h.left])
      (show sharp (H * sharp V) = H * sharp V by rw [sharp_mul,sharp_sharp,n.right]) (sharp C)
    have k : H*(C*(H*sharp V)) = H*sharp V := by
      rw [← Matrix.mul_assoc C,← Matrix.mul_assoc,← Matrix.mul_assoc,e]
    rw [sharp_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,n.right]
    simpa only [sharp_sharp,Matrix.mul_assoc,k] using b
  have z : H*(sharp D*V)*sharp H = 0 := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,n.right,← Matrix.mul_assoc (sharp D),
      ← Matrix.mul_assoc H,← Matrix.mul_assoc H,eq_neg_of_add_eq_zero_right h.right,
      neg_mul,Matrix.mul_assoc D,w,mul_zero,neg_zero,zero_mul]
  have b : ((sharp (C*H)*(C*H))*(sharp D*V)).trace=0 := by
    rw [sharp_mul,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
      Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc H,z,mul_zero,mul_zero,trace_zero]
  rw [sharp_sub,sharp_one,Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,Matrix.sub_mul,
    Matrix.sub_mul,Matrix.sub_mul,one_mul,trace_sub,trace_sub,trace_sub,r,l,b]
  abel

theorem cut_of_inverse (z : sharp H * H = 0) (w : H * sharp H = 0) (e : H*C*H=H) :
    Cut H (sharp (1-C*H) * (1-C*H)) := by
  let T := 1-C*H
  have f : H*T=0 := by rw [show T = _ from rfl,Matrix.mul_sub,mul_one,← Matrix.mul_assoc,e,sub_self]
  have g : T*sharp H=sharp H := by
    rw [show T = _ from rfl,Matrix.sub_mul,one_mul,Matrix.mul_assoc,w,mul_zero,sub_zero]
  have h : H*sharp T = H := by simpa only [sharp_mul,sharp_sharp] using congrArg sharp g
  have b : sharp T*T*(sharp T*T)=sharp T*T := by
    rw [Matrix.mul_assoc]
    have i : T*(sharp T*T)=sharp T*T := by
      conv => lhs; lhs; unfold T
      rw [Matrix.sub_mul,one_mul,Matrix.mul_assoc,← Matrix.mul_assoc H,h,f,mul_zero,sub_zero]
    have j : sharp T*sharp T=sharp T := by
      rw [← sharp_mul]
      congr 1
      conv => lhs; lhs; unfold T
      rw [Matrix.sub_mul,one_mul,Matrix.mul_assoc,f,mul_zero,sub_zero]
    rw [i,← Matrix.mul_assoc,j]
  refine ⟨by simp,b,by rw [← Matrix.mul_assoc,h,f],
    ?_,fun _ _ d n => keep_trace e z d n⟩
  intro A B l r
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  have i : T*B=B := by
    unfold T
    rw [Matrix.sub_mul,one_mul,Matrix.mul_assoc,r,mul_zero,sub_zero]
  have j : A*sharp T=A := by
    unfold T
    rw [sharp_sub,sharp_one,sharp_mul,Matrix.mul_sub,mul_one,← Matrix.mul_assoc,l,zero_mul,sub_zero]
  rw [i,← Matrix.mul_assoc,j]

theorem exists_cut (z : sharp H * H = 0) (w : H * sharp H = 0) :
    ∃ P, Cut H P := by
  obtain ⟨_,e⟩ := inner_inverse H
  exact ⟨_,cut_of_inverse z w e⟩

end SP03.Series
end
