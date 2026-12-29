module

public import FR11.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination

/-!
# Attainment of the minimum and dimension bounds

The explicit coordinate family works over both fields, including in dimension
zero. A real-linear slice through a basis vector yields the lower bounds
`d` over the reals and `2d-1` over the complexes.
-/

@[expose] public section

noncomputable section

open Matrix

namespace FR11

variable {𝕜 : Type*} [RCLike 𝕜] {d m n : ℕ}

theorem differenceCone_hermitian {X : Matrix (Fin d) (Fin d) 𝕜}
    (h : X ∈ differenceCone 𝕜 d) : X.IsHermitian := by
  obtain ⟨x, y, rfl⟩ := h
  exact (lift_hermitian x).sub (lift_hermitian y)

/-- Only the rank implication is intended here. The converse would fail
for rank-two semidefinite matrices. -/
theorem differenceCone_rank {X : Matrix (Fin d) (Fin d) 𝕜}
    (h : X ∈ differenceCone 𝕜 d) : X.rank ≤ 2 := by
  obtain ⟨x, y, rfl⟩ := h
  let U : Matrix (Fin d) (Fin 2) 𝕜 := Matrix.of fun i j => ![x i, y i] j
  let V : Matrix (Fin 2) (Fin d) 𝕜 := Matrix.of fun i j => ![star (x j), -star (y j)] i
  have hf : lift x - lift y = U * V := by
    ext i j
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [hf]
  exact (rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

/-- One Hermitian measurement for an ordered pair of indices. -/
def coordinate (𝕜 : Type*) [RCLike 𝕜] (i j : Fin d) : Matrix (Fin d) (Fin d) 𝕜 :=
  let E := Matrix.single j i (1 + RCLike.I : 𝕜)
  E + Eᴴ

theorem coordinate_hermitian (i j : Fin d) : (coordinate 𝕜 i j).IsHermitian :=
  Matrix.isHermitian_add_transpose_self _

theorem coordinate_trace (X : Matrix (Fin d) (Fin d) 𝕜) (i j : Fin d) :
    trace (coordinate 𝕜 i j * X) =
      (1 + RCLike.I) * X i j + (1 - RCLike.I) * X j i := by
  simp only [coordinate, conjTranspose_single, star_add, star_one,
    RCLike.star_def, RCLike.conj_I, add_mul (Matrix.single _ _ _) _ X,
    trace_add, trace_single_mul, smul_eq_mul, sub_eq_add_neg]

/-- The `d²` coordinates distinguish all Hermitian matrices. -/
theorem coordinate_injective {X : Matrix (Fin d) (Fin d) 𝕜} (hX : X.IsHermitian)
    (h : ∀ i j, trace (coordinate 𝕜 i j * X) = 0) : X = 0 := by
  ext i j
  have ha := h i j
  have hb := h j i
  rw [coordinate_trace] at ha hb
  have hw : starRingEnd 𝕜 (X i j) = X j i := hX.apply j i
  change X i j = 0
  have hre : (RCLike.re (X i j) : 𝕜) = 0 := by
    rw [RCLike.re_eq_add_conj, hw]
    linear_combination ha / 4 + hb / 4
  have him : (RCLike.im (X i j) : 𝕜) = 0 := by
    rw [RCLike.im_eq_conj_sub, hw]
    linear_combination hb / 4 - ha / 4
  rw [← RCLike.re_add_im (X i j), hre, him, zero_mul, zero_add]

def coordinateFamily (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Family 𝕜 d (d * d) :=
  fun k => coordinate 𝕜 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem coordinate_retrieves : Retrieves (coordinateFamily 𝕜 d) := by
  rw [retrieves_iff_kernel]
  ext X
  constructor
  · rintro ⟨hk, hx⟩
    change linearMeasurement (coordinateFamily 𝕜 d) X = 0 at hk
    apply coordinate_injective (differenceCone_hermitian hx)
    intro i j
    have he := congrFun hk (finProdFinEquiv (i,j))
    simpa only [coordinateFamily, linearMeasurement, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply, Pi.zero_apply] using he
  · rintro (rfl : X = 0)
    exact ⟨Submodule.zero_mem _, 0, 0, (sub_self _).symm⟩

theorem feasible_square : Feasible 𝕜 d (d * d) :=
  ⟨coordinateFamily 𝕜 d, fun _ => coordinate_hermitian _ _, coordinate_retrieves⟩

theorem minimum_feasible : Feasible 𝕜 d (minimum 𝕜 d) :=
  minimum_feasible_of feasible_square

theorem Feasible.mono (h : Feasible 𝕜 d m) (hle : m ≤ n) : Feasible 𝕜 d n := by
  obtain ⟨A, hA, hr⟩ := h
  let B : Family 𝕜 d n := fun j => if h : j.val < m then A ⟨j.val, h⟩ else 0
  refine ⟨B, ?_, ?_⟩
  · intro j
    unfold B
    split
    · exact hA _
    · exact isHermitian_zero
  · intro x y he
    apply hr
    funext j
    simpa [quad, B, j.isLt] using congrFun he (j.castLE hle)

theorem feasible_iff : Feasible 𝕜 d m ↔ minimum 𝕜 d ≤ m :=
  ⟨minimum_le, minimum_feasible.mono⟩

theorem minimum_eq_iff :
    minimum 𝕜 d = m ↔ Feasible 𝕜 d m ∧ ∀ n, Feasible 𝕜 d n → m ≤ n := by
  rw [feasible_iff]
  exact ⟨fun e => ⟨e.le, fun _ h => e.ge.trans (minimum_le h)⟩,
    fun h => h.1.antisymm (h.2 _ minimum_feasible)⟩

/-- A real-linear hyperplane parametrization in the complex case. -/
def slice (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (ℝ × (Fin n → 𝕜)) →ₗ[ℝ] (Fin (n + 1) → 𝕜) where
  toFun z := Fin.cons (α := fun _ => 𝕜) (z.1 : 𝕜) z.2
  map_add' z w := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' c z := by
    funext i
    cases i using Fin.cases <;> simp [RCLike.real_smul_eq_coe_mul]

/-- Polarization at the first coordinate, restricted to a transverse slice. -/
def sliceMeasurement (A : Family 𝕜 (n + 1) m) :
    (ℝ × (Fin n → 𝕜)) →ₗ[ℝ] (Fin m → ℝ) where
  toFun z j := RCLike.reCLM ((A j *ᵥ slice 𝕜 n z) 0)
  map_add' u v := by
    funext j
    simp only [map_add, mulVec_add, Pi.add_apply]
  map_smul' c z := by
    funext j
    simp only [map_smul, mulVec_smul, Pi.smul_apply, RingHom.id_apply]

theorem slice_injective {A : Family 𝕜 (n + 1) m}
    (hA : ∀ j, (A j).IsHermitian) (hr : Retrieves A) :
    Function.Injective (sliceMeasurement A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  let e : Fin (n + 1) → 𝕜 := Pi.single 0 1
  let v := slice 𝕜 n z
  have he : star e = e := by
    funext i
    simp [e, Pi.single_apply]
  have hv : quad A (e + v) = quad A (e - v) := by
    funext j
    have hcross : star e ⬝ᵥ (A j *ᵥ v) + star v ⬝ᵥ (A j *ᵥ e) = 0 := by
      rw [← (hA j).star_dotProduct_mulVec_comm e v, he, RCLike.star_def, RCLike.add_conj]
      have hj : RCLike.re ((A j *ᵥ v) 0) = 0 := congrFun hz j
      simp only [e, single_dotProduct, one_mul, hj, RCLike.ofReal_zero, mul_zero]
    simp only [quad, star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub]
    linear_combination 2 * hcross
  have hl := lift_eq_iff_phase.mpr (hr _ _ hv)
  have h0 : (z.1 : 𝕜) = 0 := by
    have hh := congrArg (fun M => M 0 0) hl
    simp only [lift_apply, Pi.add_apply, Pi.sub_apply, e, Pi.single_eq_same,
      v, slice, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
      star_add, star_sub, star_one, RCLike.star_def, RCLike.conj_ofReal] at hh
    linear_combination hh / 4
  apply Prod.ext
  · exact RCLike.ofReal_injective (K := 𝕜) (by simpa using h0)
  · funext i
    have hh := congrArg (fun M => M i.succ 0) hl
    simp only [lift_apply, Pi.add_apply, Pi.sub_apply, e, Pi.single_eq_same,
      v, slice, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ,
      h0, add_zero, sub_zero, star_one, mul_one] at hh
    change z.2 i = 0
    linear_combination hh / 2

theorem Feasible.slice_bound [Module.Finite ℝ 𝕜] (h : Feasible 𝕜 (n + 1) m) :
    1 + n * Module.finrank ℝ 𝕜 ≤ m := by
  obtain ⟨A, hA, hr⟩ := h
  have he := LinearMap.finrank_le_finrank_of_injective (f := sliceMeasurement A)
    (slice_injective hA hr)
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Module.finrank_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul] at he
  exact he

theorem Feasible.real_bound (h : Feasible ℝ d m) : d ≤ m := by
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    simpa [Module.finrank_self, Nat.add_comm] using h.slice_bound

theorem Feasible.complex_bound (h : Feasible ℂ d m) : 2 * d - 1 ≤ m := by
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    have hb := h.slice_bound
    rw [Complex.finrank_real_complex] at hb
    omega

theorem lower_real : d ≤ minimum ℝ d := Feasible.real_bound minimum_feasible
theorem lower_complex : 2 * d - 1 ≤ minimum ℂ d := Feasible.complex_bound minimum_feasible

end FR11
