module
public import SP03.TrioTriangle

/-! Three bits determine all six rows of the aligned left frame for fixed multipliers. -/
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

def nonzeroBit (x y : ℂ) := if x=0 then bit y else bit x
def signs3 (P : Frame 3 ℂ) :=
  (bit (xx P 1),bit (yy P 1),nonzeroBit (xx P 2) (yy P 2))

theorem recover_pair {x' y' : ℂ} (a : x^2=x'^2) (b : y^2=y'^2)
    (c : x*y=x'*y') (k : nonzeroBit x y=nonzeroBit x' y') : x=x' ∧ y=y' := by
  by_cases l : x=0
  · have e : x'=0 := sq_eq_zero_iff.mp (by rw [← a,l];ring)
    simp [nonzeroBit,l,e] at k
    exact ⟨l.trans e.symm,Slice.Four.decode b k⟩
  have n : x'≠0 := fun e => pow_ne_zero 2 l (by rw [a,e];ring)
  simp [nonzeroBit,l,n] at k
  have d := Slice.Four.decode a k
  exact ⟨d,mul_left_cancel₀ n (by rw [← d,c,d])⟩

theorem recover_frame (g : AlgebraicIndependent ℚ d)
    (h : Model d X P Q u s t) (k : Model d Y E H u s t)
    (a : Aligned P) (b : Aligned E) (z : signs3 P=signs3 E) : P=E := by
  have m := mass_eq g h k
  have f := h.triangle g
  have l := k.triangle g
  have j := horizontal m a b f l (h.slope_ne g 0) (first_mass g h)
  have w (i : Fin 3) : xx P i^2=xx E i^2 ∧ yy P i^2=yy E i^2 := by
    have d : xx P i^2-yy P i^2=xx E i^2-yy E i^2 :=
      mul_left_cancel₀ (h.slope_ne g i) (congrFun j i)
    have y : xx P i^2+yy P i^2=xx E i^2+yy E i^2 := congrFun m i
    exact ⟨by linear_combination (y+d)/2, by linear_combination (y-d)/2⟩
  obtain ⟨x,y,n⟩ := Prod.mk.inj z |>.imp_right Prod.mk.inj
  have r : xx P 1=xx E 1 := Slice.Four.decode (w 1).1 x
  have v : yy P 1=yy E 1 := Slice.Four.decode (w 1).2 y
  have e : xx P 2*yy P 2=xx E 2*yy E 2 := by
    have j := f.2.trans l.2.symm
    have p : yy P 0=0 := a.2
    have q : yy E 0=0 := b.2
    simp [ver,Fin.sum_univ_succ,r,v,p,q] at j
    exact j.resolve_right (h.slope_ne g 2)
  have c (i) : xx P i=xx E i ∧ yy P i=yy E i := by
    fin_cases i
    · exact ⟨a.1.trans ((congrArg rt (congrFun m 0)).trans b.1.symm),a.2.trans b.2.symm⟩
    · exact ⟨r,v⟩
    exact recover_pair (w 2).1 (w 2).2 e n
  ext i j
  rcases i with i|i <;> rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact (c i).1
  · exact (c i).2
  · rw [(h.partner g i).1,(k.partner g i).1,(c i).2]
  · rw [(h.partner g i).2,(k.partner g i).2,(c i).1]

theorem same_matrix (g : AlgebraicIndependent ℚ d)
    (h : Model d X P Q u s t) (k : Model d Y P H u s t) : X=Y := by
  have v := h.force.1.symm
  rw [h.gram,← k.gram,k.force.1] at v
  have w : Q=H := by
    ext i j
    have l := congrArg (fun M => M i j) v
    simp only [diagonal_mul] at l
    exact mul_left_cancel₀ ((distinct_data g).1 _) l
  rw [h.prod,k.prod,w]

end Trio

end SP03.Series.Gauge.Plane
end

