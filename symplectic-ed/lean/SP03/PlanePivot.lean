module
public import SP03.PlaneTransport

/-! A nonzero block and its reverse give pivots for both frames. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

def Anchors (A : Frame m ℂ) :=
  ∃ i k, A i 0≠0 ∧ A i 1=0 ∧ A i.swap 1=0 ∧ A k 0=0 ∧ A k.swap 0=0 ∧ A k 1≠0

def pick (i k : Idx m) (a b : ℂ) : Frame m ℂ :=
  of fun j => ![if j=i then a else 0,if j=k then b else 0]

theorem pick_mul (Y : ComplexMat m) (i k u : Idx m) (a b : ℂ) :
    (Y*pick i k a b) u 0=Y u i*a ∧ (Y*pick i k a b) u 1=Y u k*b := by
  simp only [pick,Matrix.mul_apply,of_apply,cons_val_zero,cons_val_one,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,and_self]

theorem picked (A : Frame m ℂ) (i k : Idx m) (j : Fin 2) :
    ((pick i k 1 1)ᵀ*A) 0 j=A i j ∧ ((pick i k 1 1)ᵀ*A) 1 j=A k j := by
  simp only [pick,Matrix.mul_apply,transpose_apply,of_apply,cons_val_zero,cons_val_one,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,and_self]

theorem anchor_frames (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (r : Y.rank=2) :
    ∃ A B E H : Frame m ℂ, Y=A*Bᵀ ∧ Eᵀ*A=1 ∧ Hᵀ*B=1 ∧ Anchors A ∧ Anchors B := by
  obtain ⟨i,j,v⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! b; exact g.nz (ext fun i j => b i j)

  obtain ⟨k,l,u,t,w,p,q,b,c⟩ : ∃ k l, Y k l≠0 ∧ Y i l=0 ∧ Y i.swap l=0 ∧
      Y k j=0 ∧ Y k.swap j=0 ∧ Y i l.swap=0 ∧ Y k j.swap=0 := by
    rcases reverse_hit a g.right g.left v with h|h
    · exact ⟨j,i,h,g.diag _,by simpa using g.mate i.swap,g.diag _,
        by simpa using g.mate j.swap,g.mate _,g.mate _⟩
    · exact ⟨j.swap,i.swap,h,g.mate _,g.diag _,by simpa using g.mate j.swap,
        by simpa using g.diag j,by simpa using g.diag i,g.diag _⟩
  let E := pick i k 1 1
  let H := pick j l (Y i j)⁻¹ (Y k l)⁻¹
  let A := Y*H
  let B := Yᵀ*E
  have z : Eᵀ*A=1 := by
    ext x y
    have s := picked A i k
    have n := pick_mul Y j l
    fin_cases x <;> fin_cases y
    · exact (s 0).1.trans ((n i _ _).1.trans (mul_inv_cancel₀ v))
    · exact (s 1).1.trans ((n i _ _).2.trans (by simp [t]))
    · exact (s 0).2.trans ((n k _ _).1.trans (by simp [p]))
    · exact (s 1).2.trans ((n k _ _).2.trans (mul_inv_cancel₀ u))
  have o : Hᵀ*B=1 := by
    rw [show B=Yᵀ*E from rfl,← Matrix.mul_assoc,← transpose_mul]
    exact back_pair z
  refine ⟨A,B,E,H,projection_rank r z,z,o,⟨i,k,?_⟩,⟨j,l,?_⟩⟩
  · simp only [A,H,(pick_mul _ _ _ _ _ _).1,(pick_mul _ _ _ _ _ _).2,w,t,p,q,zero_mul,
      mul_inv_cancel₀ v,mul_inv_cancel₀ u,one_ne_zero,ne_eq,not_false_eq_true,and_self]
  · simp only [B,E,(pick_mul _ _ _ _ _ _).1,(pick_mul _ _ _ _ _ _).2,transpose_apply,
      mul_one,b,c,p,t,v,u,ne_eq,not_false_eq_true,and_self]

end Pole

end SP03.Series.Gauge.Plane
end

