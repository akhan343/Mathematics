module
public import RA18.Spectral
@[expose] public section

/-! Orthogonal projectors and the principal-submatrix formulation of RA-18. -/

open Matrix Finset Module
noncomputable section
namespace RA18.Projector

variable {n r : ℕ}

/-- The isometry determines an orthogonal projection of the specified trace. -/
theorem properties {U : Frame (Fin n) r} (ho : ortho U) :
    (U * Uᵀ).IsHermitian ∧ (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ ∧
      (U * Uᵀ).trace = (r : ℝ) := by
  change Uᵀ * U = 1 at ho
  refine ⟨by simpa using (gram_psd Uᵀ).1, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, ho, Matrix.one_mul]
  · rw [trace_mul_comm, ho, trace_one, Fintype.card_fin]

/-- Normalize a basis of the image. This also covers projections of rank zero. -/
private theorem image {k : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hh : P.IsHermitian) (hp : P * P = P)
    (hk : finrank ℝ P.mulVecLin.range = k) :
    ∃ U : Frame (Fin n) k, ortho U ∧ U * Uᵀ = P := by
  let R := P.mulVecLin.range
  let b : Basis (Fin k) ℝ R := finBasisOfFinrankEq ℝ R hk
  let A : Frame (Fin n) k := Matrix.of fun i j => (b j).val i
  have ha : full A := mulVec_injective_iff.mpr (b.linearIndependent.map' R.subtype
    (LinearMap.ker_eq_bot.mpr R.injective_subtype))
  have hpa : P * A = A := by
    ext i j
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (b j).property
    change P *ᵥ y = (b j).val at hy
    change (P *ᵥ (b j).val) i = (b j).val i
    rw [← hy, mulVec_mulVec, hp]
  have hspan (x : Fin n → ℝ) : ∃ y : Fin k → ℝ, P *ᵥ x = A *ᵥ y := by
    let v : R := ⟨P *ᵥ x, LinearMap.mem_range.mpr ⟨x,rfl⟩⟩
    refine ⟨b.repr v, ?_⟩
    have h := congrArg R.subtype (b.sum_repr v)
    rw [map_sum] at h
    ext i
    have hi := congrFun h.symm i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hi
    exact hi.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  let U := normalizeFrame A
  have hu : Uᵀ * U = 1 := normalized ha
  have hpu : P * U = U := by
    unfold U normalizeFrame
    rw [← Matrix.mul_assoc, hpa]
  have hut : Uᵀ * P = Uᵀ := by
    simpa only [transpose_mul, show Pᵀ = P from hh.isSymm] using congrArg transpose hpu
  have hua : U * root A = A := by
    unfold U normalizeFrame
    rw [Matrix.mul_assoc, nonsing_inv_mul _ (root_unit ha), Matrix.mul_one]
  have hqa : (U * Uᵀ) * A = A := by
    rw [← hua, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  have hqp : (U * Uᵀ) * P = P := by
    apply ext_of_mulVec_single
    intro j
    obtain ⟨y, hy⟩ := hspan (Pi.single j 1)
    rw [← mulVec_mulVec, hy, mulVec_mulVec, hqa]
  refine ⟨U, hu, ?_⟩
  rwa [Matrix.mul_assoc, hut] at hqp

/-- A finite real Hermitian idempotent of trace r is the row Gram
matrix of a real matrix with r orthonormal columns. -/
theorem factor (P : Matrix (Fin n) (Fin n) ℝ) (hh : P.IsHermitian)
    (hp : P * P = P) (ht : P.trace = (r : ℝ)) :
    ∃ U : Frame (Fin n) r, ortho U ∧ U * Uᵀ = P := by
  obtain ⟨U, hu, he⟩ := image P hh hp rfl
  have h := (properties hu).2.2
  rw [he, ht, Nat.cast_inj] at h
  exact image P hh hp h.symm

#print axioms factor

/-- The principal-submatrix problem has a positive-semidefinite target
with shift 1/n. Every embedding of the r labels is allowed. -/
def principal (n r : ℕ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, P.IsHermitian → P * P = P → P.trace = (r : ℝ) →
    ∃ e : Fin r ↪ Fin n, (P.submatrix e e - (1 / (n : ℝ)) • 1).PosSemidef

/-- Quadratic inverse-norm condition in precisely the same scale as the
principal-submatrix problem. -/
theorem at_rows (hn : 0 < n) (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) :
    ((U * Uᵀ).submatrix e e - (1 / (n : ℝ)) • 1).PosSemidef ↔
      floorAt n (rows U e) := by
  have h := RA18.projection_iff U e
  rw [Fintype.card_fin] at h
  rw [← h]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro q
    simpa only [smul_sub, smul_smul, one_div, mul_inv_cancel₀ hn'.ne', one_smul]
      using q.smul hn'.le
  · intro q
    simpa only [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hn'.ne', one_smul]
      using q.smul (inv_pos.mpr hn').le

theorem statement_iff (hn : 0 < n) : statement n r ↔ principal n r := by
  constructor
  · intro h P hh hp ht
    obtain ⟨U, hu, he⟩ := factor P hh hp ht
    obtain ⟨e, hq⟩ := h U hu
    rw [← he]
    exact ⟨e, (at_rows hn U e).mpr hq⟩
  · intro h U hu
    obtain ⟨hh, hp, ht⟩ := properties hu
    obtain ⟨e, hq⟩ := h (U * Uᵀ) hh hp ht
    exact ⟨e, (at_rows hn U e).mp hq⟩

theorem conjecture_iff :
    Conjecture ↔ ∀ n r : ℕ, 1 ≤ r → r < n → principal n r := by
  exact ⟨fun h n r hr hn => (statement_iff (Nat.zero_lt_of_lt hn)).mp (h n r hr hn),
    fun h n r hr hn => (statement_iff (Nat.zero_lt_of_lt hn)).mpr (h n r hr hn)⟩

#print axioms conjecture_iff
end RA18.Projector
