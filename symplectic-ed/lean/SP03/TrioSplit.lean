module
public import SP03.TrioRoot

/-! Exhaustive splitting of every full three-pair fiber, including singular and repeated spectra. -/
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

def top (d : Idx 3 → ℂ) (i : Fin 3) := d (.inl i)
def bot (d : Idx 3 → ℂ) (i : Fin 3) := d (.inr i)
theorem free_top (g : AlgebraicIndependent ℚ d) : Free (top d) (bot d) :=
  free_orient g (fun _ => true)

theorem nonzero_scalar (g : AlgebraicIndependent ℚ d)
    (h : ∀ i, Hits X i) (w : X=P*Qᵀ) (f : Forces d P Q s t)
    (tr : u+u=(Qᵀ*Q*(Pᵀ*P)).trace) (det : u*u=(Qᵀ*Q*(Pᵀ*P)).det) :
    u≠0 := by
  let z := ((Qᵀ*Q).det-s^2)*((Pᵀ*P).det-t^2)
  have b : Equal.Lines (top d) (bot d) u (s*t) z := by
    intro i
    obtain ⟨e,j,n⟩ := h i
    have r : P (signIndex i e) 0≠0 ∨ P (signIndex i e) 1≠0 := by
      by_contra! a
      exact n (by rw [w,Matrix.mul_apply,Fin.sum_univ_two,a.1,a.2];ring)
    have k := row_condition g _ (by simp) (by simp) tr det f.1 f.2 r
    unfold top bot z
    rcases k with v|v <;> cases e <;>
      simp [signIndex,pairRow,evalCell] at v <;> linear_combination -v
  exact (Equal.good (free_top g) b).1

def Repeated (d : Idx 3 → ℂ) (X : ComplexMat 3) :=
  ∃ P Q u, Record d X P Q (fun _ => u)

theorem classify (g : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (h : ∀ i, Hits X i) (rank : X.rank=2) :
    Slice.Four.Admissible X ∨ Repeated d X := by
  obtain ⟨P,Q,E,H,w,b,q⟩ := thin_factor X rank
  obtain ⟨s,t,f⟩ := forces c w b q
  obtain ⟨u,v,tr,det⟩ := roots_exist (Qᵀ*Q*(Pᵀ*P))
  by_cases e : u=v
  · subst v
    have n := nonzero_scalar g h w f tr det
    have y := scalar g (by simp) (by simp) tr det f.1 f.2 b
    have l : IsUnit (Pᵀ*P).det := by
      rw [det_mul] at det
      exact isUnit_of_mul_isUnit_right (isUnit_iff_ne_zero.mpr
        (by rw [← det];exact mul_ne_zero n n) : IsUnit ((Qᵀ*Q).det*(Pᵀ*P).det))
    obtain ⟨M,N,k⟩ := realize_scalar c h w q l y
    exact Or.inr ⟨M,N,u,k⟩
  exact Or.inl (different g c h w b q f tr det e)

end Trio

end SP03.Series.Gauge.Plane
end

