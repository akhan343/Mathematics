module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Uniform matrix measurements and optimal kernels

The rank of a matrix is Mathlib's column rank. All maps and all dimensions are
real. The recovery condition is imposed on every pair of low-rank inputs.
-/

@[expose] public section

open Matrix Module

namespace RA17

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d m r k c : ℕ}

/-- The trace-pairing map for the supplied measurements. -/
noncomputable def measure (A : Fin m → Mat d) : Mat d →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i => (traceLinearMap (Fin d) ℝ ℝ).comp (LinearMap.mulLeft ℝ (A i)ᵀ)

theorem measure_apply (A : Fin m → Mat d) (X : Mat d) (i : Fin m) :
    measure A X i = Matrix.trace ((A i)ᵀ * X) := rfl

theorem measure_sum (A : Fin m → Mat d) (X : Mat d) (i : Fin m) :
    measure A X i = ∑ j, ∑ k, A i j k * X j k := by
  simp only [measure_apply, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

/-- A list of matrices representing the coordinates of a linear map. -/
noncomputable def probes (f : Mat d →ₗ[ℝ] (Fin m → ℝ)) : Fin m → Mat d :=
  fun i => Matrix.of fun j k => f (Matrix.single j k 1) i

theorem measure_probes (f : Mat d →ₗ[ℝ] (Fin m → ℝ)) : measure (probes f) = f := by
  apply LinearMap.ext
  intro X
  funext i
  rw [measure_sum]
  have hx : X = ∑ j, ∑ k, X j k • Matrix.single j k (1 : ℝ) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using X.matrix_eq_sum_single
  calc
    _ = f (∑ j, ∑ k, X j k • Matrix.single j k (1 : ℝ)) i := by
      simp only [probes, of_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    _ = _ := by rw [← hx]

/-- Injectivity restricted to matrices of rank at most `r`. -/
def Uniform (r : ℕ) (A : Fin m → Mat d) : Prop :=
  ∀ X Y : Mat d, X.rank ≤ r → Y.rank ≤ r → measure A X = measure A Y → X = Y

def Achievable (d r m : ℕ) : Prop := ∃ A : Fin m → Mat d, Uniform r A

theorem rank_le_iff (X : Mat d) : X.rank ≤ k ↔
    ∃ B : Matrix (Fin d) (Fin k) ℝ, ∃ C : Matrix (Fin k) (Fin d) ℝ, X = B * C :=
  X.rank_le_iff_exists_eq_mul k

/-- Split an inner dimension of `2*r` into two blocks of size `r`. -/
theorem rank_le_iff_difference (X : Mat d) :
    X.rank ≤ 2 * r ↔ ∃ Y Z : Mat d, Y.rank ≤ r ∧ Z.rank ≤ r ∧ X = Y - Z := by
  rw [two_mul]
  constructor
  · intro h
    obtain ⟨B, C, rfl⟩ := (rank_le_iff X).mp h
    let f : Fin r → Fin (r + r) := Fin.castAdd r
    let g : Fin r → Fin (r + r) := Fin.natAdd r
    let Y := B.submatrix id f * C.submatrix f id
    let Z := B.submatrix id g * C.submatrix g id
    refine ⟨Y, -Z, (rank_le_iff Y).mpr ⟨_, _, rfl⟩, ?_, ?_⟩
    · rw [rank_neg]
      exact (rank_le_iff Z).mpr ⟨_, _, rfl⟩
    · rw [sub_neg_eq_add]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      rfl
  · rintro ⟨Y, Z, hY, hZ, rfl⟩
    rw [sub_eq_add_neg]
    exact (Matrix.rank_add_le _ _).trans (by rw [rank_neg]; exact Nat.add_le_add hY hZ)

/-- The kernel test uses the entire doubled-rank cone. -/
theorem uniform_iff (A : Fin m → Mat d) :
    Uniform r A ↔ ∀ X : Mat d, X.rank ≤ 2 * r → measure A X = 0 → X = 0 := by
  constructor
  · intro h X hX h0
    obtain ⟨Y, Z, hY, hZ, rfl⟩ := (rank_le_iff_difference X).mp hX
    rw [map_sub, sub_eq_zero] at h0
    exact sub_eq_zero.mpr (h Y Z hY hZ h0)
  · intro h Y Z hY hZ he
    apply sub_eq_zero.mp
    exact h _ ((rank_le_iff_difference _).mpr ⟨Y, Z, hY, hZ, rfl⟩)
      (by rw [map_sub, he, sub_self])

theorem dim_mat (d : ℕ) : finrank ℝ (Mat d) = d ^ 2 := by
  simp [Mat, finrank_matrix, sq]

/-- Any subspace of codimension at most `m` is the kernel of `m` measurements. -/
theorem exists_measure_ker (W : Submodule ℝ (Mat d)) (h : d ^ 2 ≤ m + finrank ℝ W) :
    ∃ A : Fin m → Mat d, LinearMap.ker (measure A) = W := by
  have hdim : finrank ℝ (Mat d ⧸ W) ≤ finrank ℝ (Fin m → ℝ) := by
    rw [Submodule.finrank_quotient, dim_mat, finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp hdim
  refine ⟨probes (j.comp W.mkQ), ?_⟩
  rw [measure_probes]
  ext X
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← map_zero j, hj.eq_iff,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem dim_le_measure_add_ker (A : Fin m → Mat d) :
    d ^ 2 ≤ m + finrank ℝ (LinearMap.ker (measure A)) := by
  rw [← dim_mat, ← (measure A).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right (by simpa using (measure A).range.finrank_le) _

/-- `Achievable` also allows redundant measurements. -/
theorem achievable_mono {n : ℕ} (h : Achievable d r m) (hm : m ≤ n) : Achievable d r n := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := exists_measure_ker (LinearMap.ker (measure A))
    ((dim_le_measure_add_ker A).trans (Nat.add_le_add_right hm _))
  refine ⟨B, (uniform_iff B).mpr fun X hX h0 => (uniform_iff A).mp hA X hX ?_⟩
  rw [← LinearMap.mem_ker, ← hB]
  exact h0

theorem achievable_sq (d r : ℕ) : Achievable d r (d ^ 2) := by
  obtain ⟨A, hA⟩ := exists_measure_ker (⊥ : Submodule ℝ (Mat d)) (Nat.le_add_right (d ^ 2) _)
  refine ⟨A, (uniform_iff A).mpr fun X _ h0 => ?_⟩
  rw [← LinearMap.mem_ker, hA, Submodule.mem_bot] at h0
  exact h0

open Classical in
/-- The least possible length among real measurement lists. -/
noncomputable def mu (d r : ℕ) : ℕ :=
  Nat.find (show ∃ m, Achievable d r m from ⟨_, achievable_sq d r⟩)

theorem achievable_mu (d r : ℕ) : Achievable d r (mu d r) := by
  classical
  exact Nat.find_spec (show ∃ m, Achievable d r m from ⟨_, achievable_sq d r⟩)

theorem mu_le (h : Achievable d r m) : mu d r ≤ m := by
  classical
  exact Nat.find_min' (show ∃ m, Achievable d r m from ⟨_, achievable_sq d r⟩) h

theorem mu_le_sq (d r : ℕ) : mu d r ≤ d ^ 2 := mu_le (achievable_sq d r)

theorem achievable_iff : Achievable d r m ↔ mu d r ≤ m :=
  ⟨mu_le, achievable_mono (achievable_mu d r)⟩

/-- Only zero may have corank at least `c` in the subspace. -/
def HighRank (c : ℕ) (W : Submodule ℝ (Mat d)) : Prop :=
  ∀ X : Mat d, X ∈ W → X ≠ 0 → d - c + 1 ≤ X.rank

theorem uniform_iff_highRank (h : 2 * r ≤ d) (A : Fin m → Mat d) :
    Uniform r A ↔ HighRank (d - 2 * r) (LinearMap.ker (measure A)) := by
  rw [uniform_iff]
  constructor
  · intro hA X hX hn
    have : ¬ X.rank ≤ 2 * r := fun hr => hn (hA X hr hX)
    omega
  · intro hW X hX h0
    by_contra hn
    have := hW X h0 hn
    omega

def Attained (d c k : ℕ) : Prop :=
  ∃ W : Submodule ℝ (Mat d), HighRank c W ∧ finrank ℝ W = k

open Classical in
/-- Maximal dimension among real linear subspaces of the required minimum rank. -/
noncomputable def M (d c : ℕ) : ℕ := Nat.findGreatest (Attained d c) (d ^ 2)

theorem attained_M (d c : ℕ) : Attained d c (M d c) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _)
    (show Attained d c 0 from ⟨⊥, by simp [HighRank], by simp⟩)

theorem dim_le_M {W : Submodule ℝ (Mat d)} (h : HighRank c W) : finrank ℝ W ≤ M d c := by
  classical
  exact Nat.le_findGreatest (W.finrank_le.trans_eq (dim_mat d))
    (show Attained d c (finrank ℝ W) from ⟨W, h, rfl⟩)

theorem M_le_sq (d c : ℕ) : M d c ≤ d ^ 2 := by
  obtain ⟨W, _, hw⟩ := attained_M d c
  exact hw ▸ W.finrank_le.trans_eq (dim_mat d)

/-- Optimal measurement counts and optimal admissible kernel dimensions are complementary. -/
theorem mu_eq_sq_sub_M (h : 2 * r < d) : mu d r = d ^ 2 - M d (d - 2 * r) := by
  apply Nat.le_antisymm
  · obtain ⟨W, hW, hw⟩ := attained_M d (d - 2 * r)
    obtain ⟨A, hA⟩ := exists_measure_ker (m := d ^ 2 - M d (d - 2 * r)) W (by omega)
    exact mu_le ⟨A, (uniform_iff_highRank h.le A).mpr (hA.symm ▸ hW)⟩
  · obtain ⟨A, hA⟩ := achievable_mu d r
    have := dim_le_M ((uniform_iff_highRank h.le A).mp hA)
    have := dim_le_measure_add_ker A
    omega

/-- When `d ≤ 2r` every nonzero direction is forbidden. -/
theorem mu_full (h : d ≤ 2 * r) : mu d r = d ^ 2 := by
  apply Nat.le_antisymm (mu_le_sq d r)
  obtain ⟨A, hA⟩ := achievable_mu d r
  have hi : Function.Injective (measure A) :=
    (injective_iff_map_eq_zero _).mpr fun X => (uniform_iff A).mp hA X (X.rank_le_width.trans h)
  simpa [dim_mat] using LinearMap.finrank_le_finrank_of_injective hi

#print axioms measure_probes
#print axioms rank_le_iff_difference
#print axioms uniform_iff
#print axioms exists_measure_ker
#print axioms achievable_mu
#print axioms mu_le_sq
#print axioms achievable_iff
#print axioms uniform_iff_highRank
#print axioms attained_M
#print axioms dim_le_M
#print axioms mu_eq_sq_sub_M
#print axioms mu_full

end RA17
