module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Generalized phase retrieval

The signal space is `Fin d → 𝕜`.  No restriction is imposed on the rank or
inertia of the Hermitian measurement matrices.  The quadratic output is kept
in the scalar field, where each coordinate is fixed by conjugation.  The
kernel test uses precisely differences of two Hermitian rank-one lifts
(including zero lifts).
-/

@[expose] public section

noncomputable section

open Matrix

namespace FR11

variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

abbrev Family (𝕜 : Type*) (d m : ℕ) := Fin m → Matrix (Fin d) (Fin d) 𝕜

/-- The quadratic output of a family of matrices at a signal. -/
def quad (A : Family 𝕜 d m) (x : Fin d → 𝕜) (j : Fin m) : 𝕜 :=
  star x ⬝ᵥ (A j *ᵥ x)

theorem quad_selfAdjoint {A : Family 𝕜 d m} (hA : ∀ j, (A j).IsHermitian)
    (x : Fin d → 𝕜) (j : Fin m) : star (quad A x j) = quad A x j :=
  (hA j).star_dotProduct_mulVec_comm x x

/-- Equality modulo the global phase. The definition includes the zero signal. -/
def Phase (x y : Fin d → 𝕜) : Prop := ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x

/-- Recovery of *every* signal up to phase, with no auxiliary norm measurement. -/
def Retrieves (A : Family 𝕜 d m) : Prop :=
  ∀ x y, quad A x = quad A y → Phase x y

/-- Feasibility of a measurement count, with self-adjointness imposed here. -/
def Feasible (𝕜 : Type*) [RCLike 𝕜] (d m : ℕ) : Prop :=
  ∃ A : Family 𝕜 d m, (∀ j, (A j).IsHermitian) ∧ Retrieves A

/-- The smallest feasible count. See `minimum_feasible` for attainment. -/
def minimum (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ :=
  sInf {m : ℕ | Feasible 𝕜 d m}

theorem minimum_le (h : Feasible 𝕜 d m) : minimum 𝕜 d ≤ m :=
  Nat.sInf_le (s := {n : ℕ | Feasible 𝕜 d n}) h

theorem minimum_feasible_of (h : Feasible 𝕜 d m) : Feasible 𝕜 d (minimum 𝕜 d) :=
  Nat.sInf_mem (s := {n : ℕ | Feasible 𝕜 d n}) ⟨m, h⟩

/-- The Hermitian lift `x x^*`. -/
def lift (x : Fin d → 𝕜) : Matrix (Fin d) (Fin d) 𝕜 := vecMulVec x (star x)

@[simp] theorem lift_apply (x : Fin d → 𝕜) (i k : Fin d) :
    lift x i k = x i * star (x k) := rfl

@[simp] theorem lift_eq_zero {x : Fin d → 𝕜} : lift x = 0 ↔ x = 0 := by
  simp [lift]

theorem lift_hermitian (x : Fin d → 𝕜) : (lift x).IsHermitian := by
  apply IsHermitian.ext
  intro i k
  simp [mul_comm]

/-- Equality of the lifted matrices is exactly phase equivalence. -/
theorem lift_eq_iff_phase {x y : Fin d → 𝕜} : lift x = lift y ↔ Phase x y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · have hy := lift_eq_zero.mp (h.symm.trans (lift_eq_zero.mpr hx))
      exact ⟨1, norm_one, by simp [hx, hy]⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hn : ‖x i‖ = ‖y i‖ := by
      have hh := congrArg norm (congrArg (fun M => M i i) h)
      simp only [lift_apply, norm_mul, norm_star] at hh
      nlinarith [norm_nonneg (x i), norm_nonneg (y i)]
    have hy : star (y i) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_star, ← hn]
      exact norm_ne_zero_iff.mpr hi
    refine ⟨star (x i) / star (y i), ?_, ?_⟩
    · rw [norm_div, norm_star, norm_star, ← hn, div_self (norm_ne_zero_iff.mpr hi)]
    · funext k
      have hk : x k * star (x i) = y k * star (y i) := congrArg (fun M => M k i) h
      change y k = star (x i) / star (y i) * x k
      rw [mul_comm, ← mul_div_assoc, hk, mul_div_cancel_right₀ _ hy]
  · rintro ⟨c, hc, rfl⟩
    have hcc : c * star c = 1 := by
      change c * starRingEnd 𝕜 c = 1
      rw [RCLike.mul_conj, hc]
      simp
    ext i k
    simp only [lift_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    calc
      _ = (c * star c) * (x i * star (x k)) := by rw [hcc, one_mul]
      _ = _ := by ring

/-- Ambient linear measurement operator, restricted to Hermitian matrices as needed. -/
def linearMeasurement (A : Family 𝕜 d m) :
    Matrix (Fin d) (Fin d) 𝕜 →ₗ[𝕜] (Fin m → 𝕜) where
  toFun X j := trace (A j * X)
  map_add' X Y := by ext j; simp [mul_add]
  map_smul' c X := by ext j; simp

theorem linearMeasurement_lift (A : Family 𝕜 d m) (x : Fin d → 𝕜) :
    linearMeasurement A (lift x) = quad A x := by
  funext j
  change trace (A j * vecMulVec x (star x)) = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rfl

/-- Includes zero and rank-one matrices. Rank-two semidefinite matrices
are not added to the test. -/
def differenceCone (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Set (Matrix (Fin d) (Fin d) 𝕜) :=
  {X | ∃ x y, X = lift x - lift y}

/-- The kernel criterion uses the exact difference cone. -/
theorem retrieves_iff_kernel {A : Family 𝕜 d m} :
    Retrieves A ↔ (LinearMap.ker (linearMeasurement A) : Set _) ∩
      differenceCone 𝕜 d = {0} := by
  constructor
  · intro h
    ext X
    constructor
    · rintro ⟨hk, x, y, rfl⟩
      change linearMeasurement A (lift x - lift y) = 0 at hk
      rw [map_sub, linearMeasurement_lift, linearMeasurement_lift, sub_eq_zero] at hk
      exact sub_eq_zero.mpr (lift_eq_iff_phase.mpr (h x y hk))
    · rintro (rfl : X = 0)
      exact ⟨Submodule.zero_mem _, 0, 0, (sub_self _).symm⟩
  · intro h x y he
    rw [← lift_eq_iff_phase, ← sub_eq_zero]
    change lift x - lift y ∈ ({0} : Set _)
    rw [← h]
    refine ⟨?_, x, y, rfl⟩
    change linearMeasurement A (lift x - lift y) = 0
    rw [map_sub, linearMeasurement_lift, linearMeasurement_lift, he, sub_self]

section Real

/-- Nonsingularity of the induced real bilinear map. -/
def Nonsingular (A : Family ℝ d m) : Prop :=
  ∀ u v : Fin d → ℝ, (∀ j, u ⬝ᵥ (A j *ᵥ v) = 0) → u = 0 ∨ v = 0

theorem phase_real_iff {x y : Fin d → ℝ} : Phase x y ↔ y = x ∨ y = -x := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hc
    rcases hc with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, norm_one, (one_smul _ _).symm⟩
    · exact ⟨-1, by simp, by simp⟩

theorem bilinear_symm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (u v : Fin d → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  simpa only [star_trivial] using hM.star_dotProduct_mulVec_comm u v

theorem polarization {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian)
    (x y : Fin d → ℝ) (j : Fin m) :
    (x + y) ⬝ᵥ (A j *ᵥ (x - y)) = quad A x j - quad A y j := by
  simp only [quad, star_trivial, mulVec_sub, add_dotProduct, dotProduct_sub,
    bilinear_symm (hA j) x y]
  ring

theorem retrieves_iff_nonsingular {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) :
    Retrieves A ↔ Nonsingular A := by
  constructor
  · intro h u v hz
    have he : quad A (u + v) = quad A (u - v) := by
      funext j
      simp only [quad, star_trivial, mulVec_add, mulVec_sub, add_dotProduct,
        sub_dotProduct, dotProduct_add, dotProduct_sub, ← bilinear_symm (hA j) u v, hz]
      ring
    rcases phase_real_iff.mp (h _ _ he) with hp | hp
    · right
      funext i
      have := congrFun hp i
      simp only [Pi.sub_apply, Pi.add_apply] at this
      exact show v i = 0 by linarith
    · left
      funext i
      have := congrFun hp i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at this
      exact show u i = 0 by linarith
  · intro h x y he
    have hz : ∀ j, (x + y) ⬝ᵥ (A j *ᵥ (x - y)) = 0 := by
      intro j
      rw [polarization hA, he, sub_self]
    rw [phase_real_iff]
    rcases h _ _ hz with ha | hs
    · exact Or.inr (eq_neg_of_add_eq_zero_left (by rwa [add_comm]))
    · exact Or.inl (sub_eq_zero.mp hs).symm

/-- Extract the explicit matrices by evaluation on ordered pairs of basis vectors. -/
def matrices (B : (Fin d → ℝ) → (Fin d → ℝ) → Fin m → ℝ) : Family ℝ d m :=
  fun j => Matrix.of fun i k => B (Pi.single i 1) (Pi.single k 1) j

variable {B : (Fin d → ℝ) → (Fin d → ℝ) → Fin m → ℝ}

theorem matrices_hermitian (hs : ∀ u v, B u v = B v u) :
    ∀ j, (matrices B j).IsHermitian := by
  intro j
  apply IsHermitian.ext
  intro i k
  rw [star_trivial]
  exact congrFun (hs _ _) j

theorem matrices_apply (hs : ∀ u v, B u v = B v u)
    (ha : ∀ u v w, B (u + v) w = B u w + B v w)
    (hc : ∀ (c : ℝ) u v, B (c • u) v = c • B u v)
    (u v : Fin d → ℝ) (j : Fin m) : u ⬝ᵥ (matrices B j *ᵥ v) = B u v j := by
  let b : LinearMap.BilinForm ℝ (Fin d → ℝ) :=
    LinearMap.mk₂ ℝ (fun x y => B x y j)
      (fun x y z => congrFun (ha x y z) j) (fun c x y => congrFun (hc c x y) j)
      (fun x y z => by rw [hs x, ha, hs y x, hs z x]; rfl)
      (fun c x y => by rw [hs x, hc, hs y x]; rfl)
  have e : matrices B j = b.toMatrix' := by
    ext i k
    rw [LinearMap.BilinForm.toMatrix'_apply]
    rfl
  rw [e, ← toBilin'_apply', toBilin'_toMatrix']
  rfl

theorem matrices_retrieves (hs : ∀ u v, B u v = B v u)
    (ha : ∀ u v w, B (u + v) w = B u w + B v w)
    (hc : ∀ (c : ℝ) u v, B (c • u) v = c • B u v)
    (hn : ∀ u v, B u v = 0 → u = 0 ∨ v = 0) :
    Retrieves (matrices B) := by
  apply (retrieves_iff_nonsingular (matrices_hermitian hs)).mpr
  intro u v h
  apply hn u v
  funext j
  exact (matrices_apply hs ha hc u v j).symm.trans (h j)

theorem feasible_of_bilinear (hs : ∀ u v, B u v = B v u)
    (ha : ∀ u v w, B (u + v) w = B u w + B v w)
    (hc : ∀ (c : ℝ) u v, B (c • u) v = c • B u v)
    (hn : ∀ u v, B u v = 0 → u = 0 ∨ v = 0) :
    Feasible ℝ d m :=
  ⟨matrices B, matrices_hermitian hs, matrices_retrieves hs ha hc hn⟩

end Real

end FR11
