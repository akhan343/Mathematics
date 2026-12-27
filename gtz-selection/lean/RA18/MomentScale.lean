module
public import RA18.FourthDefs
@[expose] public section
/-! Homogeneity of the three-column objective in its second moment. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth

private lemma tri_scale (X Y Z : Op) (s t : ℝ) :
    tri X (s • Y) (t • Z) = (s*t) * tri X Y Z := by
  simp only [tri,mul_sum, Matrix.smul_apply, smul_eq_mul]
  iterate 6 refine sum_congr rfl fun _ _ => ?_
  ring

theorem objective_scale (X : Op) (C : Mat) (s t : ℝ) :
    objective X (t • C) s = objective X C (s*t^2) := by
  have he : sqr (flat (t • C)) = t^2 • sqr (flat C) := by
    ext i j
    simp only [sqr, flat, of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h := tri_scale X X (sqr (flat C)) 1 (t^2)
  rw [one_smul,one_mul] at h
  simp only [objective,he,h,tri_scale,Matrix.det_smul,Fintype.card_fin,J]
  ring

theorem R_symm {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ) (t : ℝ) :
    (t • R A d).IsSymm := by
  ext i j
  simp only [R, transpose_apply, Matrix.smul_apply, of_apply]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  ring

end RA18.Fourth
#print axioms RA18.Fourth.objective_scale
