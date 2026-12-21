module
public import SP03.TrioSlope

/-! Three linear moments determine all three paired row norms. -/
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

def mass (P : Frame 3 ℂ) (i : Fin 3) := P (.inl i) 0^2+P (.inl i) 1^2
def wt (d : Idx 3 → ℂ) (P : Frame 3 ℂ) (u t : ℂ) (i : Fin 3) :=
  mass P i/denom d u t i
def mix (q : Slice.Four.V ℂ) : Slice.Four.V ℂ := ![q 0+q 1,q 2,q 3,0]

theorem Model.weights (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t) :
    ∑ i, wt d P u t i • mix (gradient (top d i) (bot d i) (pointU u s t))=![2,0,0,0] := by
  have z := (normalize_cells h.norm h.gram h.isot h.isoQ h.force).2
  unfold Slice.Four.Forms at z
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib] at z
  have k (i : Fin 3) :
      wt d P u t i • mix (gradient (top d i) (bot d i) (pointU u s t)) =
      mix (row (dataRows P Q (.inl i)) + row (dataRows P Q (.inr i))) := by
    have a : top d i≠0 := (distinct_data g).1 _
    have b : bot d i≠0 := (distinct_data g).1 _
    obtain ⟨c,l⟩ := cell_gradient (h.rows.1 i) a b (h.clear g).1
    obtain ⟨e,r⟩ := cell_gradient (h.rows.2 i) a b (h.clear g).1
    have n : wt d P u t i=c+e := by
      rw [wt,div_eq_iff ((h.clear g).2 i),add_mul]
      exact congrArg₂ (·+·) (congrFun l 0) (congrFun r 0)
    have w : mix (row (dataRows P Q (.inl i)) + row (dataRows P Q (.inr i)))=
        mix (row (first P Q i) + row (second P Q i)) := by
      funext j
      fin_cases j <;> simp [mix,Slice.Four.row,dataRows,first,second,(J_apply _ _ _).1,
        (J_apply _ _ _).2] <;> ring
    rw [n,w,l,r,← add_smul]
    funext j
    fin_cases j <;> simp [mix,mul_add]
  simp_rw [k]
  have a (i) := congrFun z i
  have u₀ := a 0
  have u₁ := a 1
  have u₂ := a 2
  have u₃ := a 3
  simp [Finset.sum_apply,goal] at u₀ u₁ u₂ u₃
  funext j
  fin_cases j <;> simp [mix,Finset.sum_apply,Finset.sum_add_distrib,u₀,u₁,u₂,u₃]
  norm_num

def Moments (A B c : Triple ℂ) :=
  ∑ i,c i=0 ∧ ∑ i, A i*B i*c i=0 ∧ ∑ i,(A i^2+B i^2)*c i= -2

theorem Model.moments (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t) :
    Moments (top d) (bot d) (wt d P u t) := by
  let c := wt d P u t
  have n : s^2-u*u*t^2≠0 := (h.clear g).1
  have l (j) := congrFun (h.weights g) j
  have a := l 0
  have b := l 1
  have e := l 2
  simp [mix,Finset.sum_apply,gradient,pointU,Fin.sum_univ_succ] at a b e
  have z : c 0+c 1+c 2=0 := by
    apply (mul_eq_zero.mp (show (s^2-u*u*t^2)*(c 0+c 1+c 2)=0 from ?_)).resolve_left n
    unfold c
    linear_combination s*b-t*e
  unfold c at z
  unfold Moments
  simp [Fin.sum_univ_succ]
  refine ⟨by linear_combination z,?_,?_⟩
  · apply (mul_eq_zero.mp (show (s^2-u*u*t^2)*_=0 from ?_)).resolve_left n
    linear_combination s*(1-t^2)*e-t*(u*u-s^2)*b
  · linear_combination 2*u*(1-t^2)*z-a

end Trio

end SP03.Series.Gauge.Plane
end

