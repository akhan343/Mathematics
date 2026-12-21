module
public import SP03.BoundaryRouteWindow

/-! The moving hyperplane also detects contact orders between two branches, without individual bounds. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge


variable {m : ℕ} {p q : ℚ} {X Y Z : Mat m F} {d : Idx m → ℂ}

def gap (U X Z : Mat m F) := value U X - value U Z

theorem gap_diff (c : critical (input d Y) X) (f : critical (input d Y) Z)
    (j : low p Y) (l : low q (X-Z)) (a : ℂ) (δ : Derivation ℚ ℂ ℂ) (r : ∀ i, δ (d i)=0) :
    a * ((q+p:ℚ):ℂ) * (gap (input d Y) X Z).coeff (q+p) +
      δ ((gap (input d Y) X Z).coeff (q+p)) =
      -2 * pairing (part q (X-Z)) (part p (md (differentiate a δ) Y)) := by
  let D := differentiate a δ
  have t : md D (input d Y)=md D Y := by
    rw [differentiate_input]
    have z : md δ (diagonal d)=0 := by
      ext i k; by_cases h : i=k <;> simp [md,h,r]
    rw [z,show datum (0 : ComplexMat m)=0 by ext i k : 1; simp [datum],zero_add]
  have e : D (gap (input d Y) X Z) = -2 * pairing (X-Z) (md D Y) := by
    rw [gap,map_sub,Ray.series_envelope c,Ray.series_envelope f,t]
    simp only [pairing,transpose_sub,Matrix.sub_mul,trace_sub]
    ring
  have nz (s : F) : -2*s= -(s+s) := by ring
  rw [nz] at e
  have w := congrArg (fun x : F => x.coeff (q+p)) e
  simp only [D,coeff_diff,HahnSeries.coeff_neg,HahnSeries.coeff_add,
    Ray.first_pair l (low_diff a δ j)] at w
  linear_combination w

theorem contact (c : critical (input d Y) X) (f : critical (input d Y) Z)
    (j : low p Y) (v : 0<p) (l : low q (X-Z)) (w : part q (X-Z)≠0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    (gap (input d Y) X Z).coeff (q+p)≠0 ∧
    (pairing (part q (X-Z)) (part p Y)=0 ↔ q= -p) := by
  have a : (gap (input d Y) X Z).coeff (q+p)≠0 := by
    intro g
    apply w
    ext i k
    obtain ⟨δ,r,b⟩ := vary h (Matrix.single i k 1)
    have t := gap_diff c f j l 0 δ r
    rw [g,mul_zero,map_zero,add_zero,Ray.first_diff,b,pairing,trace_mul_comm,
      trace_single_mul,one_smul,transpose_apply] at t
    exact (mul_eq_zero.mp t.symm).resolve_left (by norm_num)
  have r := gap_diff c f j l 1 0 (fun _ => rfl)
  rw [euler_part,one_mul,zero_apply,add_zero,pairing,Matrix.mul_smul,
    trace_smul,smul_eq_mul,← mul_assoc] at r
  have t : (-2:ℂ) * p ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast v.ne')
  refine ⟨a,?_⟩
  rw [pairing,← mul_eq_zero_iff_left t,← r,mul_eq_zero,or_iff_left a,Rat.cast_eq_zero]
  exact eq_neg_iff_add_eq_zero.symm

end SP03.Series.BoundaryRoute
end
