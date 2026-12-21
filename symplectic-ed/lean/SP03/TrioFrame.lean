module
public import SP03.TrioDistinct

/-! Frame equations without regularity of the right Gram matrix. -/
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


def Forces (d : Idx 3 → ℂ) (P Q : Frame 3 ℂ) (s t : ℂ) :=
  P*(Qᵀ*Q)+std 3 ℂ*P*(s • cross)=diagonal d*Q ∧
  Q*(Pᵀ*P)+std 3 ℂ*Q*(t • cross)=diagonal d*P

theorem forces (c : central (diagonal d) X) (p : X=P*Qᵀ) (h : Eᵀ*P=1) (l : Hᵀ*Q=1) :
    ∃ s t, Forces d P Q s t := by
  have a := incident_iff.mp c
  have za : skew ((diagonal d-X)*Q*Pᵀ*std 3 ℂ) := by
    simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc] using a.2.2
  have zb : skew ((diagonal d-X)ᵀ*P*Qᵀ*std 3 ℂ) := by
    simpa only [p,Matrix.mul_assoc] using a.1.2
  obtain ⟨s,y⟩ := recover h za
  obtain ⟨t,z⟩ := recover l zb
  rw [proportional s,Matrix.sub_mul] at y
  rw [proportional t,transpose_sub,diagonal_transpose,Matrix.sub_mul] at z
  rw [p,Matrix.mul_assoc] at y
  rw [p,transpose_mul,transpose_transpose,Matrix.mul_assoc] at z
  exact ⟨_,_,(sub_eq_iff_eq_add'.mp y).symm,(sub_eq_iff_eq_add'.mp z).symm⟩

def dataRows (P Q : Frame 3 ℂ) (i : Idx 3) : V ℂ :=
  ![P i 0,(Slice.Four.J 3 ℂ*P) i 1,Q i 0,(Slice.Four.J 3 ℂ*Q) i 1]
def pars (l : Fin 2 → ℂ) (s t : ℂ) : V ℂ := ![l 0,l 1,s,t]

theorem normalize_cells (a : Pᵀ*P=1) (b : Qᵀ*Q=diagonal l)
    (k : Pᵀ*std 3 ℂ*P=0) (j : Qᵀ*std 3 ℂ*Q=0) (h : Forces d P Q s t) :
    Slice.Four.Valid d (pars l s t) (dataRows P Q) := by
  let x : Slice.Four.X 3 := Sum.elim (Slice.pack l (s • cross) (t • cross)) (join P Q)
  have y : point x=pars l s t := by
    simp [point,x,Slice.par,Slice.pack,cross,pars]
  rw [← y]
  change Slice.Four.Valid d (point x) (readV x)
  refine ⟨(op_cells d x).mp ?_,(forms_iff x).mp ?_⟩
  · rw [← Gauge.split (Slice.vec x),Slice.op_zero,diagonal_transpose]
    have p : Slice.diagP (Slice.par x)=l := by
      funext i; fin_cases i <;> rfl
    have u : Slice.alt (Slice.par x) false=s • cross := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Slice.alt,x,Slice.par,Slice.pack,cross]
    have v : Slice.alt (Slice.par x) true=t • cross := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Slice.alt,x,Slice.par,Slice.pack,cross]
    rw [p,u,v,← stdJ,← b]
    exact ⟨h.1,by simpa only [a,Matrix.mul_one] using! h.2⟩
  · rw [← stdJ]
    change Slice.quad (std 3 ℂ) (join P Q) 1=0
    funext ⟨i,j'⟩
    fin_cases i <;> fin_cases j' <;> simp [Slice.quad,show fstM (join P Q)=P from rfl,show sndM (join P Q)=Q from rfl,a,k,j]

end Trio

end SP03.Series.Gauge.Plane
end

