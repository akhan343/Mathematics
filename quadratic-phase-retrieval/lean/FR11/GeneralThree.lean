module

public import FR11.GeneralPauli
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Instances.Matrix

/-!
# The three-dimensional lower bounds over both fields

The middle eigenvalue need not be selected continuously. We use an odd
continuous function made out of traces and the determinant whose zero
set on Hermitian three-by-three matrices is the difference cone.
-/

@[expose] public section

noncomputable section

open Matrix

namespace FR11.Three

variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

abbrev Mat (𝕜 : Type*) := Matrix (Fin 3) (Fin 3) 𝕜

/-- The second elementary symmetric function on the eigenvalues. -/
def sigma (X : Mat 𝕜) : ℝ :=
  ((RCLike.re X.trace)^2 - RCLike.re (X * X).trace) / 2

/-- An odd scalar detecting a zero middle eigenvalue. -/
def detector (X : Mat 𝕜) : ℝ :=
  RCLike.re X.det - RCLike.re X.trace * max 0 (sigma X)

theorem detector_neg (X : Mat 𝕜) : detector (-X) = -detector X := by
  simp only [detector, sigma, det_neg, Fintype.card_fin, trace_neg, map_neg, neg_sq,
    neg_mul_neg]
  norm_num
  ring

theorem detector_continuous : Continuous (detector (𝕜 := 𝕜)) := by
  have hi : Continuous (fun X : Mat 𝕜 => X) := continuous_id
  have ht := RCLike.continuous_re.comp hi.matrix_trace
  have hs := RCLike.continuous_re.comp (hi.matrix_mul hi).matrix_trace
  exact (RCLike.continuous_re.comp hi.matrix_det).sub
    (ht.mul (continuous_const.max (((ht.pow 2).sub hs).div_const 2)))

theorem trace_square (X : Mat 𝕜) (h : X.IsHermitian) :
    trace (X * X) = ∑ i, (h.eigenvalues i : 𝕜) * (h.eigenvalues i : 𝕜) := by
  conv_lhs =>
    rw [h.spectral_theorem, ← map_mul, diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, trace_diagonal]
  rfl

theorem detector_spec (X : Mat 𝕜) (h : X.IsHermitian) :
    let a := h.eigenvalues 0
    let b := h.eigenvalues 1
    let c := h.eigenvalues 2
    detector X = a*b*c - (a+b+c) * max 0 (a*b+a*c+b*c) := by
  simp only [detector, sigma, h.trace_eq_sum_eigenvalues, h.det_eq_prod_eigenvalues,
    trace_square X h, Fin.sum_univ_three, Fin.prod_univ_three, ← RCLike.ofReal_mul,
    ← RCLike.ofReal_add, RCLike.ofReal_re]
  congr 3
  ring

theorem detector_scalar {a b c : ℝ}
    (h : a*b*c - (a+b+c) * max 0 (a*b + a*c + b*c) = 0) :
    a*b*c = 0 ∧ a*b + a*c + b*c ≤ 0 := by
  by_cases hs : a*b + a*c + b*c ≤ 0
  · rw [max_eq_left hs, mul_zero, sub_zero] at h
    exact ⟨h, hs⟩
  rw [max_eq_right (le_of_not_ge hs)] at h
  have hroot : (a + b) * (a + c) * (b + c) = 0 := by
    linear_combination -h
  exfalso
  apply hs
  rcases mul_eq_zero.mp hroot with h' | h'
  · rcases mul_eq_zero.mp h' with ha | ha
    · rw [show b = -a by linarith]
      nlinarith [sq_nonneg a]
    · rw [show c = -a by linarith]
      nlinarith [sq_nonneg a]
  · rw [show c = -b by linarith]
    nlinarith [sq_nonneg b]

theorem one_lift (i : Fin d) {a : ℝ} (ha : 0 ≤ a) :
    lift (Pi.single i (Real.sqrt a : 𝕜)) = Matrix.single i i (a : 𝕜) := by
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp only [lift_apply, Pi.single_eq_same, Matrix.single_apply_same,
        RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, Real.mul_self_sqrt ha]
    · simp [hk, Ne.symm hk]
  · simp [Pi.single_apply, hj, Ne.symm hj]

theorem two_entries (i j : Fin d) {a b : ℝ} (hab : a*b ≤ 0) :
    Matrix.single i i (a : 𝕜) + Matrix.single j j (b : 𝕜) ∈ differenceCone 𝕜 d := by
  rcases mul_nonpos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨Pi.single i (Real.sqrt a : 𝕜), Pi.single j (Real.sqrt (-b) : 𝕜), ?_⟩
    rw [one_lift i ha, one_lift j (neg_nonneg.mpr hb), RCLike.ofReal_neg]
    rw [← Matrix.single_neg, sub_neg_eq_add]
  · refine ⟨Pi.single j (Real.sqrt b : 𝕜), Pi.single i (Real.sqrt (-a) : 𝕜), ?_⟩
    rw [one_lift j hb, one_lift i (neg_nonneg.mpr ha), RCLike.ofReal_neg]
    rw [← Matrix.single_neg, sub_neg_eq_add, add_comm]

theorem diagonal_in_cone (f : Fin 3 → ℝ)
    (he : f 0 * f 1 * f 2 = 0) (hs : f 0*f 1 + f 0*f 2 + f 1*f 2 ≤ 0) :
    diagonal (RCLike.ofReal ∘ f) ∈ differenceCone 𝕜 3 := by
  have hdiag : diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ f) =
      Matrix.single 0 0 (f 0 : 𝕜) + Matrix.single 1 1 (f 1 : 𝕜) +
        Matrix.single 2 2 (f 2 : 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag]
  rcases mul_eq_zero.mp he with h | h
  · rcases mul_eq_zero.mp h with h | h
    · simp only [h, RCLike.ofReal_zero, Matrix.single_zero, zero_add]
      exact two_entries _ _ (by simpa [h] using hs)
    · simp only [h, RCLike.ofReal_zero, Matrix.single_zero, add_zero]
      exact two_entries _ _ (by simpa [h] using hs)
  · simp only [h, RCLike.ofReal_zero, Matrix.single_zero, add_zero]
    exact two_entries _ _ (by simpa [h] using hs)

theorem detector_zero {X : Mat 𝕜} (h : X.IsHermitian) (hz : detector X = 0) :
    X ∈ differenceCone 𝕜 3 := by
  rw [detector_spec X h] at hz
  obtain ⟨he, hs⟩ := detector_scalar hz
  obtain ⟨u, v, hd⟩ := diagonal_in_cone (𝕜 := 𝕜) h.eigenvalues he hs
  rw [h.spectral_theorem, hd, Unitary.conjStarAlgAut_apply]
  let U := (h.eigenvectorUnitary : Mat 𝕜)
  refine ⟨U *ᵥ u, U *ᵥ v, ?_⟩
  rw [mul_sub, sub_mul]
  simp only [lift, mul_vecMulVec, vecMulVec_mul, star_eq_conjTranspose, star_mulVec]
  rfl

/-- Three real diagonal entries and three scalar off-diagonal entries. -/
abbrev Coords (𝕜 : Type*) := (Fin 3 → ℝ) × (Fin 3 → 𝕜)

def assemble (𝕜 : Type*) [RCLike 𝕜] : Coords 𝕜 →ₗ[ℝ] Mat 𝕜 where
  toFun z := !![(z.1 0 : 𝕜), z.2 0, z.2 1;
    star (z.2 0), (z.1 1 : 𝕜), z.2 2;
    star (z.2 1), star (z.2 2), (z.1 2 : 𝕜)]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' r z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RCLike.real_smul_eq_coe_mul]

theorem assemble_hermitian (z : Coords 𝕜) : (assemble 𝕜 z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [assemble]

theorem assemble_injective : Function.Injective (assemble 𝕜) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h := fun i j => congrArg (fun M => M i j) hz
  apply Prod.ext
  · funext i
    have he := h i i
    fin_cases i <;> simpa [assemble] using he
  · funext i
    fin_cases i
    · exact h 0 1
    · exact h 0 2
    · exact h 1 2

def onHermitians (A : Family 𝕜 3 m) : Coords 𝕜 →ₗ[ℝ] (Fin m → ℝ) where
  toFun z j := RCLike.reCLM (linearMeasurement A (assemble 𝕜 z) j)
  map_add' z w := by
    funext j
    simp only [map_add, Pi.add_apply]
  map_smul' r z := by
    funext j
    rw [map_smul, RingHom.id_apply]
    change RCLike.reCLM (((linearMeasurement A).restrictScalars ℝ)
      (r • assemble 𝕜 z) j) = r • _
    rw [map_smul, Pi.smul_apply, map_smul]
    rfl

theorem onHermitians_kernel {A : Family 𝕜 3 m} (hA : ∀ j, (A j).IsHermitian)
    {z : Coords 𝕜} (hz : z ∈ LinearMap.ker (onHermitians A)) :
    linearMeasurement A (assemble 𝕜 z) = 0 := by
  funext j
  let X := assemble 𝕜 z
  have hs : starRingEnd 𝕜 (trace (A j * X)) = trace (A j * X) := by
    rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, (hA j).eq,
      (assemble_hermitian z).eq, trace_mul_comm]
  change trace (A j * X) = 0
  have hr : RCLike.re (trace (A j * X)) = 0 := congrFun (LinearMap.mem_ker.mp hz) j
  rw [← RCLike.conj_eq_iff_re.mp hs, hr, RCLike.ofReal_zero]

/-- An odd, continuous real function vanishes away from the origin
on a real vector space of dimension at least two. -/
theorem odd_zero {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (hd : 1 < Module.finrank ℝ E)
    {f : E → ℝ} (hf : Continuous f) (ho : ∀ x, f (-x) = -f x) :
    ∃ x : E, x ≠ 0 ∧ f x = 0 := by
  have hc := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank hd) (0 : E)
  obtain ⟨u, hu⟩ := hc.nonempty
  have hv : -u ∈ ({0} : Set E)ᶜ := neg_ne_zero.mpr (show u ≠ 0 from hu)
  rcases le_total (f u) 0 with hs | hs
  · exact hc.isPreconnected.intermediate_value hu hv hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f u) (f (-u)) from ⟨hs, by rw [ho]; exact neg_nonneg.mpr hs⟩)
  · exact hc.isPreconnected.intermediate_value hv hu hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f (-u)) (f u) from ⟨by rw [ho]; exact neg_nonpos.mpr hs, hs⟩)

theorem kernel_bound [Module.Finite ℝ 𝕜] {A : Family 𝕜 3 m}
    (hA : ∀ j, (A j).IsHermitian) (hr : Retrieves A) :
    Module.finrank ℝ (LinearMap.ker (onHermitians A)) ≤ 1 := by
  by_contra! hdim
  let L := (assemble 𝕜).comp (LinearMap.ker (onHermitians A)).subtype
  have hc : Continuous (detector ∘ L) :=
    detector_continuous.comp L.continuous_of_finiteDimensional
  have ho : ∀ z, (detector ∘ L) (-z) = -(detector ∘ L) z := by
    intro z
    rw [Function.comp_apply, map_neg, detector_neg]
    rfl
  obtain ⟨z, hn, hz⟩ := odd_zero hdim hc ho
  have hm : assemble 𝕜 z.val ∈
      (LinearMap.ker (linearMeasurement A) : Set _) ∩ differenceCone 𝕜 3 :=
    ⟨onHermitians_kernel hA z.property, detector_zero (assemble_hermitian z.val) hz⟩
  rw [retrieves_iff_kernel.mp hr, Set.mem_singleton_iff] at hm
  apply hn
  apply Subtype.ext
  exact assemble_injective (hm.trans (map_zero (assemble 𝕜)).symm)

theorem lower [Module.Finite ℝ 𝕜] (h : Feasible 𝕜 3 m) :
    2 + 3 * Module.finrank ℝ 𝕜 ≤ m := by
  obtain ⟨A, hA, hr⟩ := h
  have hk := kernel_bound hA hr
  have hl := (onHermitians A).range.finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at hl
  have hd := (onHermitians A).finrank_range_add_finrank_ker
  unfold Coords at hd hk hl
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hd
  omega

theorem real_three_lower : 5 ≤ minimum ℝ 3 := by
  simpa [Module.finrank_self] using lower (𝕜 := ℝ) minimum_feasible

theorem complex_three_lower : 8 ≤ minimum ℂ 3 := by
  simpa [Complex.finrank_real_complex] using lower (𝕜 := ℂ) minimum_feasible

theorem complex_three : minimum ℂ 3 = 8 :=
  Pauli.complex_three_le.antisymm complex_three_lower

end FR11.Three
