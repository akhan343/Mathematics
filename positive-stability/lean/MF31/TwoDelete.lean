module
public import MF31.Deletion
public import MF31.Scaling

/-! # Deletion cannot be iterated without controlling the square -/
@[expose] public section

namespace MF31.Examples
open Matrix Spectral
noncomputable section

def leading : Fin 3 ↪ Fin 5 :=
  ⟨![0,1,2], by decide⟩

theorem five_stable : Stable five := by
  apply (stable_iff_delete five five_both 2).mpr
  have e : five.submatrix (Fin.succAbove (2 : Fin 5)) (Fin.succAbove (2 : Fin 5)) = omitThird := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e]
  exact stability_four _ omitThird_both

private theorem cubic_root :
    ∃ z : ℂ, 0 < z.re ∧ z^3 + 13*z^2 + 54*z + 798 = 0 := by
  let f := fun x : ℝ => (3*x+13)*(3*x^2+26*x+54) - (x^3+13*x^2+54*x+798)
  have lo : f 0 < 0 := by norm_num [f]
  have hi : 0 < f 1 := by norm_num [f]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨lo.le,hi.le⟩)
  have hxp : 0 < x := hx.1.lt_of_ne (by intro he; subst x; exact lo.ne h)
  let y := Real.sqrt (3*x^2+26*x+54)
  have hy : (y:ℂ)^2 = 3*(x:ℂ)^2+26*x+54 := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ 3*x^2+26*x+54))
  have h' : (3*(x:ℂ)+13)*(3*(x:ℂ)^2+26*x+54) - ((x:ℂ)^3+13*(x:ℂ)^2+54*x+798) = 0 := by
    unfold f at h
    exact_mod_cast h
  refine ⟨x + Complex.I*y, by simpa, ?_⟩
  have hy' : (Complex.I*y)^2 = -(3*(x:ℂ)^2+26*x+54) := by
    rw [mul_pow, Complex.I_sq, hy, neg_one_mul]
  linear_combination (3*(x:ℂ)+13+Complex.I*y) * hy' - h'

theorem block_negative :
    ∃ z ∈ spectrum ℂ ((five.submatrix leading leading).map (algebraMap ℝ ℂ)), z.re < 0 := by
  obtain ⟨z,hz,he⟩ := cubic_root
  have hp : (shift (five.submatrix leading leading) z).det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [shift, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply]
    norm_num [Matrix.one_apply, leading, five]
    linear_combination he
  refine ⟨-z, ?_, by simpa⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  change (scalar (Fin 3) (-z) - Complex.ofRealHom.mapMatrix (five.submatrix leading leading)).det = 0
  rw [scalar_apply, ← smul_one_eq_diagonal, neg_smul, ← neg_add', Matrix.det_neg]
  change _ * (shift (five.submatrix leading leading) z).det = 0
  rw [hp, mul_zero]

theorem two_delete : IsP2 five ∧ Stable five ∧ ¬ Stable (five.submatrix leading leading) := by
  refine ⟨five_both,five_stable,?_⟩
  obtain ⟨z,hz,hneg⟩ := block_negative
  exact fun h => hneg.not_ge (h z hz).le

end
end MF31.Examples
