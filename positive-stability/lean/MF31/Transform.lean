module

public import MF31.Examples
import all MF31.Examples

/-! Failure of a proposed test using the square of a Cayley transform. -/
@[expose] public section
namespace MF31.Examples
open Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

def transformExample : Mat :=
  !![ 4,   3, 6, -5;
     -6,   4, 9, -6;
     -3, -13, 4, 21;
     -5, -21, 6, 34]

def transformSq : Mat :=
  !![  5,   51, 45,  -82;
     -45,    7,  0,   -9;
     -51, -554,  7,  891;
     -82, -891,  9, 1433]

theorem transform_square : transformExample * transformExample = transformSq := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [transformExample, transformSq]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem transform_both : IsP2 transformExample := by
  unfold IsP2
  rw [transform_square]
  suffices ∀ s : Finset (Fin 4), s.Nonempty →
      0 < transformExample.principalMinor s ∧ 0 < transformSq.principalMinor s from
    ⟨fun s hs => (this s hs).1, fun s hs => (this s hs).2⟩
  intro s hs
  rcases four_cover s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hs
  all_goals first
    | apply two (f := ![0]) (by decide) (by decide)
    | apply two (f := ![1]) (by decide) (by decide)
    | apply two (f := ![2]) (by decide) (by decide)
    | apply two (f := ![3]) (by decide) (by decide)
    | apply two (f := ![0,1]) (by decide) (by decide)
    | apply two (f := ![0,2]) (by decide) (by decide)
    | apply two (f := ![0,3]) (by decide) (by decide)
    | apply two (f := ![1,2]) (by decide) (by decide)
    | apply two (f := ![1,3]) (by decide) (by decide)
    | apply two (f := ![2,3]) (by decide) (by decide)
    | apply two (f := ![0,1,2]) (by decide) (by decide)
    | apply two (f := ![0,1,3]) (by decide) (by decide)
    | apply two (f := ![0,2,3]) (by decide) (by decide)
    | apply two (f := ![1,2,3]) (by decide) (by decide)
    | apply two (f := ![0,1,2,3]) (by decide) (by decide)
  all_goals
    simp only [det_fin_one, det_fin_two, det_fin_three, det4, submatrix_apply]
    norm_num [transformExample, transformSq]

def cayley (A : Mat) (t : ℝ) : Mat :=
  (A - t • (1 : Mat)) * (A + t • (1 : Mat))⁻¹

def cayleyExample : Mat :=
  !![     8/225,   172/675,   52/75, -103/225;
         -52/75,     7/225,   62/25,  -118/75;
       -172/675, -548/2025,   7/225,  302/675;
       -103/225,  -302/675,  118/75,  -52/225]

theorem transform_value : cayley transformExample 5 = cayleyExample := by
  let C : Mat := !![217/2250, -86/3375, -26/375, 103/2250;
                      26/375, 109/1125, -31/125, 59/375;
                     86/3375, 274/10125, 109/1125, -151/3375;
                    103/2250, 151/3375, -59/375, 277/2250]
  have hc : (transformExample + (5:ℝ) • (1 : Mat)) * C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> norm_num [transformExample, C, Matrix.one_apply]
  unfold cayley
  rw [inv_eq_right_inv hc]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [C, transformExample, cayleyExample, Matrix.one_apply]

private theorem triple (A : Mat) :
    A.principalMinor {0,1,2} = (A.submatrix ![0,1,2] ![0,1,2]).det := by
  let e : Fin 3 ↪ Fin 4 := ⟨![0,1,2], by decide⟩
  let g : (Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
    ⟨Subtype.val, fun i => ⟨i,Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [show ({0,1,2} : Finset (Fin 4)) = Finset.univ.map e from by decide,
    ← Matrix.principalMinor_submatrix, Matrix.principalMinor_def]
  change ((A.submatrix e e).submatrix g g).det = _
  rw [Matrix.det_submatrix_equiv_self]
  rfl

theorem transform_minor :
    let K := cayley transformExample 5
    (1 + K*K).principalMinor {0,1,2} = -12616/273375 := by
  rw [transform_value]
  dsimp only
  rw [triple, det_fin_three]
  simp only [submatrix_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num [cayleyExample, Matrix.one_apply]

theorem transform_mixed :
    let M := transformExample
    let H := M + (5:ℝ) • (1 : Mat)
    ((M*M + ((5:ℝ)^2) • (1 : Mat)).updateRow 3 ((H*H) 3)).det = -2365500 := by
  dsimp only
  rw [transform_square, det4]
  simp only [det_fin_three, submatrix_apply, updateRow_apply, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num [transformExample, transformSq, Matrix.one_apply]

theorem failure_transform : IsP2 transformExample ∧
    ¬ IsP (1 + cayley transformExample 5 * cayley transformExample 5) := by
  refine ⟨transform_both, ?_⟩
  intro h
  have hh := h {0,1,2} (by decide)
  rw [transform_minor] at hh
  norm_num at hh

end
end MF31.Examples

#print axioms MF31.Examples.failure_transform
