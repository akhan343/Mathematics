module
public import SP03.TrioAlign

/-! The two choices of orientation give different frames after alignment. -/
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


variable {V W : Fin 3 → Slice.Four.V ℂ}

def flip (b : Bool) : Sq 2 ℂ := !![1,0;0,Slice.sign b]
theorem flip_orth (b : Bool) : (flip b)ᵀ*flip b=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases b <;>
    simp [flip,Slice.sign,Matrix.mul_apply,Fin.sum_univ_two]

theorem flip_aligned (a : Aligned P) (b : Bool) : Aligned (P*flip b) := by
  have f := a.1
  unfold mass at f
  simp [Aligned,flip,mass,Matrix.mul_apply,Fin.sum_univ_two,a.2]
  simpa [a.2] using f

theorem pair_aligned (g : AlgebraicIndependent ℚ d) (h : Repeated d X) :
    ∃ R : Bool → Frame 3 ℂ, Function.Injective R ∧
      ∀ b, ∃ S u s t, Model d X (R b) S u s t ∧ Aligned (R b) := by
  obtain ⟨P,Q,u,f⟩ := h
  obtain ⟨s,t,k⟩ := model f
  have c := first_mass g k
  let K := align (P (.inl 0) 0) (P (.inl 0) 1)
  have l : Kᵀ*K=1 := align_orth c
  have v := f.turn l
  refine ⟨fun b => P*K*flip b,?_,?_⟩
  · intro b e t
    have y := congrArg (fun M : Frame 3 ℂ => (P*K)ᵀ*M) t
    simp only [← Matrix.mul_assoc,v.norm,Matrix.one_mul] at y
    have r : Slice.sign b=Slice.sign e := congrArg (fun M => M 1 1) y
    cases b <;> cases e <;> first | rfl | norm_num [Slice.sign] at r
  · intro b
    obtain ⟨s,t,z⟩ := model (v.turn (flip_orth b))
    exact ⟨_,u,s,t,z,flip_aligned (aligned c) b⟩

end Trio

end SP03.Series.Gauge.Plane
end

