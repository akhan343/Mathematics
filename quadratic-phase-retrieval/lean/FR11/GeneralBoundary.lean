module

public import FR11.GeneralChart

/-!
# The boundary derivative of an orthogonal completion

The derivative of the two normal columns along a phase orbit is a skew
two-by-two action.  We need only pointwise existence of its coefficient.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

namespace FR11.Cart

theorem curve_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (p : P) :
    HasDerivAt (fun t : ℝ => f (p + t • e i)) (pd i f p) 0 := by
  let l : ℝ → P := fun t => p + t • e i
  have h : HasDerivAt l (e i) 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const (e i)).const_add p)
  have hd := (hf.differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 h
  simpa [pd, l, Function.comp_def] using hd

theorem constant_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (p : P)
    (hc : ∀ t : ℝ, f (p + t • e i) = f p) : pd i f p = 0 := by
  have hd := curve_pd hf i p
  rw [show (fun t : ℝ => f (p + t • e i)) = (fun _ : ℝ => f p) from funext hc] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem equal_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} (hf : ContDiff ℝ ∞ f) (i j : Fin 4) (p : P)
    (hc : ∀ t : ℝ, f (p + t • e i) = f (p + t • e j)) :
    pd i f p = pd j f p := by
  have hd := curve_pd hf i p
  rw [show (fun t : ℝ => f (p + t • e i)) = (fun t : ℝ => f (p + t • e j))
      from funext hc] at hd
  exact hd.unique (curve_pd hf j p)

theorem columns_pd (A : Samples) (p : P) (hp : p 0 = 0) :
    pd 2 (columns A ∘ chart) p = columns A (chart p) * spin := by
  have hd := curve_pd ((columns_smooth A).comp chart_smooth) 2 p
  rw [← columns_spin]
  have h := (LinearMap.toContinuousLinearMap (columns A)).hasFDerivAt.comp_hasDerivAt
    0 (circle_deriv.smul_const (chart p))
  apply hd.unique
  simpa only [Function.comp_def, chart_vertical p hp] using! h

def pairingCL (ι κ : Type) [Fintype ι] [Fintype κ] :
    Matrix Ix ι ℝ →L[ℝ] Matrix Ix κ ℝ →L[ℝ] Matrix ι κ ℝ :=
  let b : Matrix Ix ι ℝ →ₗ[ℝ] Matrix Ix κ ℝ →ₗ[ℝ] Matrix ι κ ℝ :=
    LinearMap.mk₂ ℝ (fun X Y => Xᵀ * Y)
      (by intros; rw [transpose_add, Matrix.add_mul])
      (by intros; rw [transpose_smul, Matrix.smul_mul])
      (by intros; rw [Matrix.mul_add]) (by intros; rw [Matrix.mul_smul])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

theorem bilinear_curve {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {v : E} {w : F}
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) :
    HasDerivAt (fun t => L (f t) (g t)) (L v (g 0) + L (f 0) w) 0 :=
  (L.hasFDerivAt.comp_hasDerivAt 0 hf).clm_apply hg

set_option backward.isDefEq.respectTransparency.types false in
theorem pd_tmul_zero {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : P → Matrix Ix ι ℝ} {Y : P → Matrix Ix κ ℝ}
    (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    {C : Matrix ι κ ℝ} (h : ∀ q, (X q)ᵀ * Y q = C) (i : Fin 4) (p : P) :
    (pd i X p)ᵀ * Y p + (X p)ᵀ * pd i Y p = 0 := by
  have h2 := bilinear_curve (E := Matrix Ix ι ℝ) (F := Matrix Ix κ ℝ)
    (G := Matrix ι κ ℝ) (pairingCL ι κ) (curve_pd hx i p) (curve_pd hy i p)
  change HasDerivAt (fun t : ℝ => (X (p + t • e i))ᵀ * Y (p + t • e i))
    ((pd i X p)ᵀ * Y (p + (0 : ℝ) • e i) + (X (p + (0 : ℝ) • e i))ᵀ * pd i Y p)
    0 at h2
  simp only [zero_smul, add_zero, h] at h2
  exact h2.unique (hasDerivAt_const 0 C)

def combine : Tang × Normals →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Matrix.fromCols z.1 z.2
      map_add' := by
        intro a b
        ext i (j | j) <;> rfl
      map_smul' := by
        intro c a
        ext i (j | j) <;> rfl }

theorem combine_smooth {F : P → Tang} {N : P → Normals}
    (hf : ContDiff ℝ ∞ F) (hn : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (fun p => fromCols (F p) (N p)) :=
  combine.contDiff.comp (hf.prodMk hn)

theorem combine_pd {F : P → Tang} {N : P → Normals}
    (hf : ContDiff ℝ ∞ F) (hn : ContDiff ℝ ∞ N) (i : Fin 4) (p : P) :
    pd i (fun q => fromCols (F q) (N q)) p = fromCols (pd i F p) (pd i N p) :=
  (curve_pd (combine_smooth hf hn) i p).unique
    (combine.hasFDerivAt.comp_hasDerivAt 0 ((curve_pd hf i p).prodMk (curve_pd hn i p)))

theorem combine_unit {F : Tang} {N : Normals} (hi : Function.Injective F.mulVec)
    (ho : Fᵀ * N = 0) (hn : Nᵀ * N = 1) : IsUnit (fromCols F N) := by
  have ht : Nᵀ * F = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose ho
  rw [← mulVec_injective_iff_isUnit]
  change Function.Injective (fromCols F N).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [mulVecLin_apply, fromCols_mulVec] at hv
  have hb := congrArg (Matrix.mulVec Nᵀ) hv
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, ht, hn,
    zero_mulVec, zero_add, one_mulVec, mulVec_zero] at hb
  rw [hb, mulVec_zero, add_zero] at hv
  have ha := hi (hv.trans (mulVec_zero _).symm)
  funext i
  cases i with
  | inl j => exact congrFun ha j
  | inr j => exact congrFun hb j

theorem turn_span (Y : Matrix (Fin 2) (Fin 2) ℝ) (h : Yᵀ + Y = 0) :
    ∃ a : ℝ, Y = a • turn := by
  have he (i j : Fin 2) : Y j i + Y i j = 0 := congrArg (fun M => M i j) h
  refine ⟨Y 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn] <;>
    linarith [he 0 0, he 1 1, he 0 1]

theorem normal_vertical {F : P → Tang} {N : P → Normals}
    (hf : ContDiff ℝ ∞ F) (hn : ContDiff ℝ ∞ N)
    (ho : ∀ p, (F p)ᵀ * N p = 0) (hu : ∀ p, (N p)ᵀ * N p = 1)
    (p : P) (hi : Function.Injective (F p).mulVec)
    (hd : pd 2 F p = F p * spin) :
    ∃ a : ℝ, pd 2 N p = N p * (a • turn) := by
  have hp := pd_tmul_zero hf hn ho 2 p
  rw [hd, transpose_mul, Matrix.mul_assoc, ho, Matrix.mul_zero, zero_add] at hp
  have hs : ((N p)ᵀ * pd 2 N p)ᵀ + (N p)ᵀ * pd 2 N p = 0 := by
    rw [transpose_mul, transpose_transpose]
    exact pd_tmul_zero hn hn hu 2 p
  obtain ⟨a, ha⟩ := turn_span _ hs
  have ht := (isUnit_transpose _).mpr (combine_unit hi (ho p) (hu p))
  let := ht.invertible
  refine ⟨a, ?_⟩
  rw [← Matrix.mul_right_inj_of_invertible (fromCols (F p) (N p))ᵀ,
    transpose_fromCols, fromRows_mul, fromRows_mul, hp, ha,
    ← Matrix.mul_assoc, ho, Matrix.zero_mul, ← Matrix.mul_assoc, hu, Matrix.one_mul]

theorem combine_vertical {F : P → Tang} {N : P → Normals}
    (hf : ContDiff ℝ ∞ F) (hn : ContDiff ℝ ∞ N)
    (ho : ∀ p, (F p)ᵀ * N p = 0) (hu : ∀ p, (N p)ᵀ * N p = 1)
    (p : P) (hi : Function.Injective (F p).mulVec)
    (hd : pd 2 F p = F p * spin) :
    ∃ a : ℝ, pd 2 (fun q => fromCols (F q) (N q)) p =
      fromCols (F p) (N p) * (tangentTurn + a • normalTurn) := by
  obtain ⟨a, ha⟩ := normal_vertical hf hn ho hu p hi hd
  refine ⟨a, ?_⟩
  rw [combine_pd hf hn, hd, ha, tangentTurn, normalTurn, fromBlocks_smul,
    fromBlocks_add, fromCols_mul_fromBlocks]
  simp

/-- The angular boundary conditions are consequences of the phase
derivative and orthogonal completion along the shell. -/
theorem frame_from_columns {A : Samples} (hi : ∀ z, z ≠ 0 →
    Function.Injective (columns A z).mulVec)
    (N : Z → Normals) (hn : ∀ z ∈ shell, ContDiffAt ℝ ∞ N z)
    (ho : ∀ z ∈ shell, (columns A z)ᵀ * N z = 0)
    (hu : ∀ z ∈ shell, (N z)ᵀ * N z = 1) : Nonempty Frame := by
  let F : P → Tang := columns A ∘ chart
  let G : P → Normals := N ∘ chart
  let U : P → Mat := fun p => fromCols (F p) (G p)
  have hf : ContDiff ℝ ∞ F := (columns_smooth A).comp chart_smooth
  have hg : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr (fun p =>
    (hn _ (chart_mem p)).comp p chart_smooth.contDiffAt)
  have hs : ContDiff ℝ ∞ U := combine_smooth hf hg
  have hi' (p : P) : Function.Injective (F p).mulVec := hi _ (chart_ne p)
  have ho' (p : P) : (F p)ᵀ * G p = 0 := ho _ (chart_mem p)
  have hu' (p : P) : (G p)ᵀ * G p = 1 := hu _ (chart_mem p)
  have hcomp (p q : P) (he : chart p = chart q) : U p = U q := by
    simp only [U, F, G, Function.comp_apply, he]
  refine ⟨{
    U := U
    D := tangentTurn
    N := normalTurn
    smooth := hs
    unit := fun p => combine_unit (hi' p) (ho' p) (hu' p)
    commute := turns_commute
    dd := tangentTurn_trace
    nn := normalTurn_trace
    dn := turns_trace
    periodic := fun i h p => hcomp _ _ (chart_periodic i h p)
    top := fun p hp => constant_pd hs 2 p (fun t => hcomp _ _ (chart_top p hp t))
    left := fun p hp => constant_pd hs 3 p (fun t => hcomp _ _ (chart_left p hp t))
    right := fun p hp => equal_pd hs 3 2 p (fun t => hcomp _ _ (chart_right p hp t))
    vertical := fun p hp =>
      combine_vertical hf hg ho' hu' p (hi' p) (columns_pd A p hp)
  }⟩

end FR11.Cart
