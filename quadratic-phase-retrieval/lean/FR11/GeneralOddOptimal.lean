module

public import FR11.GeneralOddMargin

/-!
# Two discarded rows in odd dimensions

Discard the trace and the contrast of two diagonal blocks whose sizes
differ by one. The exact gain is strictly between its neighbors for d ≥ 5.
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability.Middle

variable {d : ℕ}

structure Split (G : Mat d) : Prop where
  herm : G.IsHermitian
  sq : G*G = 1
  tr : trace G = 1

theorem split_exists (ho : d % 2 = 1) : ∃ G : Mat d, Split G := by
  let n := d/2
  have he : d = n+1+n := by unfold n; omega
  rw [he]
  let f : Fin (n+1+n) → ℝ := Fin.append (fun _ : Fin (n+1) => 1) (fun _ : Fin n => -1)
  refine ⟨diagonal f,?_,?_,?_⟩
  · exact isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  · rw [diagonal_mul_diagonal]
    have h : (fun i => f i * f i) = fun _ => (1:ℝ) := by
      funext i
      cases i using Fin.addCases <;> simp [f]
    rw [h,diagonal_one]
  · rw [trace_diagonal,Fin.sum_univ_add]
    simp [f]

variable {G : Mat d}

theorem Split.form (h : Split G) {H : Mat d} (he : H ∈ differenceCone ℝ d) :
    trace (G*H)^2 ≤ 2*frob H - (trace H)^2 := by
  obtain ⟨x,y,rfl⟩ := he
  let B : Family ℝ d 1 := fun _ => G
  have h1 : (x+y) ⬝ᵥ (G *ᵥ (x-y)) = trace (G * (lift x-lift y)) := by
    rw [polarization (A := B) (fun _ => h.herm) x y 0,← linearMeasurement_lift,
      ← linearMeasurement_lift,mul_sub,trace_sub]
    rfl
  have h2 (v : Fin d → ℝ) : (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ v := by
    conv_lhs => lhs; rw [← vecMul_transpose]
    rw [← dotProduct_mulVec,mulVec_mulVec,
      ← conjTranspose_eq_transpose_of_trivial,h.herm.eq,h.sq,one_mulVec]
  rw [← metric,← h1]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x+y) (G *ᵥ (x-y))
  rw [← h2 (x-y)]
  simpa only [dotProduct,_root_.sq] using hc

def contrast (G : Mat d) : Mat d := (d:ℝ) • G - 1

theorem Split.contrast_hermitian (h : Split G) : (contrast G).IsHermitian :=
  (h.herm.smul (IsSelfAdjoint.all _)).sub isHermitian_one

theorem Split.contrast_trace (h : Split G) : trace (contrast G) = 0 := by
  simp [contrast,h.tr]

theorem Split.contrast_sq (h : Split G) :
    trace (contrast G * contrast G) = (d:ℝ)*((d:ℝ)^2-1) := by
  simp only [contrast,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,h.sq,
    one_mul,mul_one,trace_sub,trace_smul,trace_one,Fintype.card_fin,h.tr,smul_eq_mul]
  ring

def rows (G : Mat d) : Family ℝ d 2 :=
  ![(Real.sqrt d)⁻¹ • 1, (Real.sqrt ((d:ℝ)*((d:ℝ)^2-1)))⁻¹ • contrast G]

theorem Split.ortho (h : Split G) (hd : 3 ≤ d) : Ortho (rows G) := by
  have hp : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0:ℝ) < d := by linarith
  have h2 : 0 < (d:ℝ)*((d:ℝ)^2-1) := mul_pos h1 (by nlinarith)
  constructor
  · intro i
    fin_cases i
    · exact isHermitian_one.smul (IsSelfAdjoint.all _)
    · exact h.contrast_hermitian.smul (IsSelfAdjoint.all _)
  intro i j
  fin_cases i <;> fin_cases j
  · change trace (((Real.sqrt d)⁻¹ • (1:Mat d)) * ((Real.sqrt d)⁻¹ • (1:Mat d))) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,trace_smul,trace_smul,trace_one,
      Fintype.card_fin,smul_smul,← mul_inv,Real.mul_self_sqrt h1.le,smul_eq_mul,
      inv_mul_cancel₀ h1.ne']
  · simp [rows,h.contrast_trace]
  · simp [rows,h.contrast_trace]
  · let T := (d:ℝ)*((d:ℝ)^2-1)
    change trace (((Real.sqrt T)⁻¹ • contrast G) * ((Real.sqrt T)⁻¹ • contrast G)) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,h.contrast_sq,smul_smul,
      ← mul_inv,Real.mul_self_sqrt h2.le,smul_eq_mul,inv_mul_cancel₀ h2.ne']

theorem rows_energy (G H : Mat d) (hd : 3 ≤ d) :
    energy (rows G) H = (trace H)^2 / d + (d*trace (G*H)-trace H)^2 /
      ((d:ℝ)*((d:ℝ)^2-1)) := by
  have hp : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 < (d:ℝ)*((d:ℝ)^2-1) := mul_pos (by linarith) (by nlinarith)
  simp only [energy,Fin.sum_univ_two,rows,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul,mul_pow,inv_pow,
    Real.sq_sqrt h2.le,Real.sq_sqrt (Nat.cast_nonneg d),div_eq_inv_mul,
    contrast,sub_mul,trace_sub]

theorem energy_bound {D t v S : ℝ} (hd : 3 ≤ D) (hv : v^2 ≤ 2*S-t^2) :
    (1/2-1/(D-1/(D-2)))*(2*S-t^2) + (t^2/D + (D*v-t)^2/(D*(D^2-1))) ≤ S := by
  have h1 : 0 < D := by linarith
  have h2 : 0 < D-2 := by linarith
  have h3 : 0 < D^2-1 := by nlinarith
  have h4 : 0 < D*(D-2)-1 := by nlinarith
  have h5 : D-1/(D-2) = (D*(D-2)-1)/(D-2) := by field_simp
  rw [h5,one_div,one_div,inv_div]
  field_simp
  linear_combination 2*D*(D-2)*(D^2-1)*hv + D*sq_nonneg ((D*(D-2)-1)*t+2*v)

theorem attainable_two (hd : 3 ≤ d) (ho : d % 2 = 1) :
    Attainable d (ambient d-2) (threshold d) := by
  obtain ⟨G,hg⟩ := split_exists ho
  obtain ⟨A,ha,he⟩ := (hg.ortho hd).complement
  refine ⟨A,ha.herm,ha.contractive,(bilinear_iff ha.herm _).mpr ?_⟩
  intro H hh
  have h := he H (differenceCone_hermitian hh)
  rw [rows_energy _ _ hd] at h
  have hp : (3:ℝ) ≤ d := by exact_mod_cast hd
  unfold threshold
  linarith [energy_bound hp (hg.form hh)]

end FR11.RealStability.Middle
