module
public import SP03.TrioWeights

/-! Uniqueness of the row masses and nonvanishing of the first one. -/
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

theorem impose {c : Triple ℂ} (h : Moments A B c) :
    (Equal.coeffs A B)ᵀ *ᵥ c= ![-2,0,0] := by
  funext i
  obtain ⟨t,b,m⟩ := h
  simp [Fin.sum_univ_succ] at t b m
  fin_cases i <;> simp [Equal.coeffs,mulVec,dotProduct,Fin.sum_univ_succ]
  · linear_combination m
  · linear_combination 2*b
  · linear_combination -t

theorem mass_eq (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t)
    (k : Model d Y E H u s t) : mass P=mass E := by
  have n := Equal.lin_det (free_top g)
  have v := (impose (h.moments g)).trans (impose (k.moments g)).symm
  have l := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr
    (by rw [det_transpose];exact isUnit_iff_ne_zero.mpr n)) v
  funext i
  exact (div_left_inj₀ ((h.clear g).2 i)).mp (congrFun l i)

theorem first_mass (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t) :
    mass P 0≠0 := by
  intro e
  let c := wt d P u t
  have n : c 0=0 := by simp [c,wt,e]
  have m : Moments (top d) (bot d) c := h.moments g
  obtain ⟨a,b,k⟩ := m
  simp [Fin.sum_univ_succ,n] at a b k
  have r : top d 1*bot d 1 ≠ top d 2*bot d 2 :=
    (distinct_data g).2.2.ne (show (1:Fin 3) ≠ 2 by decide)
  have p : c 1=0 := by
    apply (mul_eq_zero.mp (show (top d 1*bot d 1-top d 2*bot d 2)*c 1=0
      from ?_)).resolve_left (sub_ne_zero.mpr r)
    linear_combination b-top d 2*bot d 2*a
  have y : c 2=0 := by linear_combination a-p
  norm_num [p,y] at k

end Trio

end SP03.Series.Gauge.Plane
end

