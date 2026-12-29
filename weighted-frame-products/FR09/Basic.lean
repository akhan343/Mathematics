module
public import TauCeti.Analysis.Matrix.GramFactorization
public import TauCeti.LinearAlgebra.Trace.Idempotent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

/-! The matrix formulation of FR-09 and its equivalence to the conference problem. -/
@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FR09

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Column norm, frame operator and pairwise angle, in matrix form. -/
structure ETF (V : Matrix (Fin d) ι ℂ) : Prop where
  unitDiag : ∀ i, (Vᴴ * V) i i = 1
  tight : V * Vᴴ = (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  angle : ∀ i j, i ≠ j → ‖(Vᴴ * V) i j‖ ^ 2 = 1 / (2 * d - 1 : ℝ)

def ExistsETF (d : ℕ) : Prop := ∃ V : Matrix (Fin d) (Fin (2*d)) ℂ, ETF V

def Conjecture : Prop := ∀ d : ℕ, 2 ≤ d → ExistsETF d

structure Conference (X : Matrix ι ι ℂ) : Prop where
  herm : Xᴴ = X
  diag : ∀ i, X i i = 0
  flat : ∀ i j, i ≠ j → ‖X i j‖ = 1
  square : X * X = ((Fintype.card ι : ℂ) - 1) • (1 : Matrix ι ι ℂ)

variable {X : Matrix ι ι ℂ}

theorem Conference.relabel (h : Conference X) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) : Conference (X.submatrix e e) where
  herm := by rw [conjTranspose_submatrix, h.herm]
  diag i := h.diag (e i)
  flat i j hij := h.flat _ _ (e.injective.ne hij)
  square := by
    rw [submatrix_mul_equiv, h.square, Fintype.card_congr e]
    ext i j
    simp [Matrix.one_apply]

def scale (d : ℕ) : ℂ := Real.sqrt (2 * d - 1)

theorem scale_pos (hd : 1 ≤ d) : 0 < (2 * d - 1 : ℝ) := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem scale_sq (hd : 1 ≤ d) : scale d * scale d = (2 * d - 1 : ℂ) := by
  unfold scale
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (scale_pos hd).le]
  push_cast
  rfl

theorem scale_ne (hd : 1 ≤ d) : scale d ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (scale_pos hd)).ne'

theorem norm_scale_sq (hd : 1 ≤ d) : ‖scale d‖ ^ 2 = (2 * d - 1 : ℝ) := by
  simp [scale, Real.sq_sqrt (scale_pos hd).le]

@[simp] theorem star_scale (d : ℕ) : star (scale d) = scale d := by simp [scale]

def gram (d : ℕ) (X : Matrix ι ι ℂ) := 1 + (scale d)⁻¹ • X

theorem Conference.gram_herm (h : Conference X) (d : ℕ) :
    (gram d X)ᴴ = gram d X := by
  simp [gram, h.herm]

theorem Conference.gram_diag (h : Conference X) (d : ℕ) (i : ι) :
    gram d X i i = 1 := by simp [gram, h.diag]

theorem Conference.gram_angle (h : Conference X) (hd : 1 ≤ d)
    (i j : ι) (hij : i ≠ j) : ‖gram d X i j‖ ^ 2 = 1 / (2 * d - 1 : ℝ) := by
  simp [gram, hij, h.flat i j hij, inv_pow, norm_scale_sq hd]

theorem Conference.gram_sq (h : Conference X) (hd : 1 ≤ d) (hc : Fintype.card ι = 2*d) :
    gram d X * gram d X = (2 : ℂ) • gram d X := by
  have he : (scale d)⁻¹ • X * (scale d)⁻¹ • X = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, h.square, hc, Nat.cast_mul, Nat.cast_ofNat,
      ← scale_sq hd, smul_smul, smul_smul, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero
        (scale_ne hd) (scale_ne hd)), one_smul]
  unfold gram
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, he, two_smul]
  abel

theorem Conference.gram_psd (h : Conference X) (hd : 1 ≤ d) (hc : Fintype.card ι = 2*d) :
    (gram d X).PosSemidef := by
  have hh := (posSemidef_conjTranspose_mul_self (gram d X)).smul
    (show (0 : ℂ) ≤ (2 : ℂ)⁻¹ by norm_num [Complex.nonneg_iff])
  rwa [h.gram_herm, h.gram_sq hd hc, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hh

theorem Conference.gram_trace (h : Conference X) (hc : Fintype.card ι = 2*d) :
    (gram d X).trace = 2 * d := by simp [Matrix.trace, diag_apply, h.gram_diag, hc]

theorem Conference.gram_rank (h : Conference X) (hd : 1 ≤ d) (hc : Fintype.card ι = 2*d) :
    (gram d X).rank = d := by
  have ht : toLin' (gram d X) * toLin' (gram d X) = (2 : ℂ) • toLin' (gram d X) := by
    rw [← map_smul, ← h.gram_sq hd hc, toLin'_mul]
    rfl
  have ht' := TauCeti.LinearMap.trace_eq_mul_finrank_range ht
  rw [trace_toLin'_eq, h.gram_trace hc, toLin'_apply', finrank_range_mulVecLin] at ht'
  have he : (d : ℂ) = ((gram d X).rank : ℂ) :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ht'
  exact (Nat.cast_injective (R := ℂ) he).symm

theorem Conference.factor (h : Conference X) (hd : 1 ≤ d) (hc : Fintype.card ι = 2*d) :
    ∃ V : Matrix (Fin d) ι ℂ, Vᴴ * V = gram d X ∧ ETF V := by
  obtain ⟨V, hV⟩ := (h.gram_psd hd hc).exists_eq_conjTranspose_mul_self_of_rank_le
    (m := Fin d) (by simp [h.gram_rank hd hc])
  refine ⟨V, hV.symm, fun i => hV ▸ h.gram_diag d i, ?_, ?_⟩
  · have htr : (V * Vᴴ).trace = 2 * d := by rw [trace_mul_comm, ← hV, h.gram_trace hc]
    have h2 : ((V * Vᴴ) * (V * Vᴴ)).trace = 2 * (2 * d) := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ V, ← Matrix.mul_assoc, ← hV, h.gram_sq hd hc,
        trace_smul, h.gram_trace hc, smul_eq_mul]
    apply sub_eq_zero.mp
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_smul, star_ofNat, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, trace_sub,
      trace_smul, h2, htr, trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  · rw [← hV]
    exact h.gram_angle hd

theorem Conference.gram_charpoly (h : Conference X) (hd : 1 ≤ d) (hc : Fintype.card ι = 2*d) :
    (gram d X).charpoly = Polynomial.X ^ d * (Polynomial.X - Polynomial.C 2) ^ d := by
  obtain ⟨V,hV,hf⟩ := h.factor hd hc
  rw [← hV, Matrix.charpoly_mul_comm_of_le Vᴴ V (by simp [hc]; omega),
    hf.tight, smul_one_eq_diagonal, charpoly_diagonal]
  simp [hc, two_mul]

theorem ETF.conference {V : Matrix (Fin d) ι ℂ} (h : ETF V) (hd : 1 ≤ d)
    (hc : Fintype.card ι = 2*d) : Conference (scale d • (Vᴴ * V - 1)) where
  herm := by simp
  diag i := by simp [h.unitDiag]
  flat i j hij := by
    have he : ‖(scale d • (Vᴴ * V - (1 : Matrix ι ι ℂ))) i j‖ ^ 2 = 1 := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero,
        smul_eq_mul, norm_mul, mul_pow, norm_scale_sq hd, h.angle i j hij]
      field_simp [(scale_pos hd).ne']
    nlinarith [norm_nonneg ((scale d • (Vᴴ * V - (1 : Matrix ι ι ℂ))) i j)]
  square := by
    have hg : (Vᴴ * V) * (Vᴴ * V) = (2 : ℂ) • (Vᴴ * V) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ V, h.tight, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_sq hd, hc, Nat.cast_mul,
      Nat.cast_ofNat, Matrix.sub_mul, Matrix.mul_sub, hg, two_smul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    abel

theorem existsETF_iff (hd : 1 ≤ d) :
    ExistsETF d ↔ ∃ X : Matrix (Fin (2*d)) (Fin (2*d)) ℂ, Conference X := by
  constructor
  · rintro ⟨V,hV⟩
    exact ⟨_, hV.conference hd (Fintype.card_fin _)⟩
  · rintro ⟨X,hX⟩
    obtain ⟨V,_,hV⟩ := hX.factor hd (Fintype.card_fin _)
    exact ⟨V,hV⟩

theorem Conference.existsETF (h : Conference X) (hd : 1 ≤ d) (hc : Fintype.card ι = 2*d) :
    ExistsETF d := by
  exact (existsETF_iff hd).mpr ⟨_, h.relabel (Fintype.equivFinOfCardEq hc).symm⟩

end FR09
