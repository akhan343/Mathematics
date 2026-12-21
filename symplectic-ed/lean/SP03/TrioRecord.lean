module
public import SP03.TrioFrame

/-! An orthonormal frame for the image suffices for the cell proof. -/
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

structure Record (d : Idx 3 → ℂ) (X : ComplexMat 3) (P Q : Frame 3 ℂ) (l : Fin 2 → ℂ) : Prop where
  prod : X=P*Qᵀ
  norm : Pᵀ*P=1
  gram : Qᵀ*Q=diagonal l
  isot : Pᵀ*std 3 ℂ*P=0
  isoQ : Qᵀ*std 3 ℂ*Q=0
  dual : ∃ H : Frame 3 ℂ, Hᵀ*Q=1
  crit : central (diagonal d) X
  hits : ∀ i, Hits X i

theorem Record.cells (f : Record d X P Q l) :
    ∃ s t, Slice.Four.Valid d (pars l s t) (dataRows P Q) ∧ HasCells (dataRows P Q) := by
  obtain ⟨H,v⟩ := f.dual
  obtain ⟨s,t,h⟩ := forces f.crit f.prod f.norm v
  refine ⟨s,t,normalize_cells f.norm f.gram f.isot f.isoQ h,?_⟩
  let y : Slice.Four.X 3 := Sum.elim 0 (join P Q)
  have e : Slice.matrix y=X := f.prod.symm
  exact full_cells (x:=y) (by rw [e];exact f.hits)

theorem Record.distinct (g : AlgebraicIndependent ℚ d) (f : Record d X P Q l)
    (a : Function.Injective l) : Slice.Four.Admissible X := by
  obtain ⟨s,t,h,b⟩ := f.cells
  have n : l 0≠0 ∧ l 1≠0 := regular g h (a.ne (show (0:Fin 2)≠1 by decide)) b
  refine ⟨P,Q,l,f.prod,f.norm,f.gram,?_,a⟩
  rw [isUnit_iff_ne_zero,det_diagonal,Fin.prod_univ_two]
  exact mul_ne_zero n.1 n.2

theorem realize {C : Sq 2 ℂ} (c : central (diagonal d) X) (h : ∀ i, Hits X i)
    (w : X=P*Qᵀ) (q : Hᵀ*Q=1)
    (i : (P*C)ᵀ*(P*C)=1) (z : X*Xᵀ*(P*C)=P*C*diagonal l) :
    Record d X (P*C) (Xᵀ*(P*C)) l := by
  let Y := P*C
  have v : Y*Yᵀ*P=P := by
    have o : C*(Yᵀ*P)=1 := by
      apply mul_eq_one_comm.mp
      rw [Matrix.mul_assoc]
      exact i
    calc
      _ = P*(C*(Yᵀ*P)) := by simp only [Y,Matrix.mul_assoc]
      _ = P := by rw [o,Matrix.mul_one]
  have p : X=Y*(Xᵀ*Y)ᵀ := by
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,w,← Matrix.mul_assoc,v]
  have k : (H*C)ᵀ*(Xᵀ*Y)=1 := by
    rw [← Matrix.mul_assoc,← transpose_mul,w,Matrix.mul_assoc P,← Matrix.mul_assoc Qᵀ,
      back_pair q,Matrix.one_mul]
    exact i
  refine ⟨p,i,?_,?_,?_,⟨H*C,k⟩,c,h⟩
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc X,z,
      ← Matrix.mul_assoc,i,Matrix.one_mul]
  · exact (frame_of_factor ⟨_,i⟩ k (by rw [← p];exact c.1.1)).1
  · have m : Xᵀ=Xᵀ*Y*Yᵀ := by simpa using congrArg Matrix.transpose p
    exact (frame_of_factor ⟨_,k⟩ i (by rw [← m]; exact c.2.1)).1

theorem by_spectrum (g : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (h : ∀ i, Hits X i) (w : X=P*Qᵀ) (q : Hᵀ*Q=1)
    (j : IsUnit (Pᵀ*P).det) (b : (Qᵀ*Q*(Pᵀ*P)).charpoly.Separable) :
    Slice.Four.Admissible X := by
  obtain ⟨R,l,u,i,a⟩ := Slice.spectral_basis b
  have z : X*Xᵀ*(P*R)=P*R*diagonal l := by
    rw [w,transpose_mul,transpose_transpose]
    simpa only [Matrix.mul_assoc] using congrArg (fun M => P*M) a
  have y : IsUnit ((P*R)ᵀ*(P*R)).det := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,det_mul,det_mul,det_transpose]
    exact u.mul (j.mul u)
  obtain ⟨D,e,v⟩ := Slice.rescale z i y
  rw [Matrix.mul_assoc P] at e v
  exact (realize c h w q e v).distinct g i

end Trio

end SP03.Series.Gauge.Plane
end

