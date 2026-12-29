module

public import FR11.GeneralStability

/-!
# Upper bound on the normalized lower gain

A traceless kernel element forces a loss of at least `2 / d` in squared
energy, assuming only ambient operator norm at most one. For dimension
four the normalized ten-row Pauli construction attains this bound.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Stability

open Pauli

variable {d m : ℕ}

/-- Encoding a Hermitian matrix by a real array of the same size. -/
def hermitize (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Mat d where
  toFun X := Matrix.of fun i j =>
    (↑(X i j + X j i) : ℂ) + (↑(X i j - X j i) : ℂ) * I
  map_add' X Y := by
    ext i j
    simp
    ring
  map_smul' c X := by
    ext i j
    simp [Complex.real_smul]
    ring

theorem hermitize_injective : Function.Injective (hermitize d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X h
  ext i j
  have h1 := congrArg (fun M => (M i j).re) h
  have h2 := congrArg (fun M => (M i j).im) h
  simp [hermitize] at h1 h2
  change X i j = 0
  linarith

theorem hermitize_hermitian (X : Matrix (Fin d) (Fin d) ℝ) :
    (hermitize d X).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [hermitize]
  ring

/-- Append the trace to the real-linear measurements. -/
def augmented (A : Family ℂ d m) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (ℝ × (Fin m → ℝ)) where
  toFun X := ((trace (hermitize d X)).re, fun j => (trace (A j * hermitize d X)).re)
  map_add' X Y := by
    apply Prod.ext
    · simp
    · funext j
      simp [mul_add]
  map_smul' c X := by
    apply Prod.ext
    · simp [Complex.real_smul]
    · funext j
      simp [Complex.real_smul]

theorem augmented_kernel {A : Family ℂ d m} (hA : ∀ j, (A j).IsHermitian)
    {X : Matrix (Fin d) (Fin d) ℝ} (hz : X ∈ LinearMap.ker (augmented A)) :
    trace (hermitize d X) = 0 ∧ linearMeasurement A (hermitize d X) = 0 := by
  have h := hermitize_hermitian X
  have he := LinearMap.mem_ker.mp hz
  constructor
  · have hr : (trace (hermitize d X)).re = 0 := congrArg Prod.fst he
    have hs : conj (trace (hermitize d X)) = trace (hermitize d X) := by
      rw [starRingEnd_apply, ← trace_conjTranspose, h.eq]
    rw [← Complex.conj_eq_iff_re.mp hs, hr, ofReal_zero]
  · funext j
    have hr : (trace (A j * hermitize d X)).re = 0 := congrArg (fun p => p.2 j) he
    have hs : conj (trace (A j * hermitize d X)) = trace (A j * hermitize d X) := by
      rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, h.eq,
        (hA j).eq, trace_mul_comm]
    change trace (A j * hermitize d X) = 0
    rw [← Complex.conj_eq_iff_re.mp hs, hr, ofReal_zero]

theorem augmented_nullity (A : Family ℂ d m) :
    d * d ≤ 1 + m + Module.finrank ℝ (LinearMap.ker (augmented A)) := by
  have hr := (augmented A).range.finrank_le
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hr
  have hn := (augmented A).finrank_range_add_finrank_ker
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at hn
  exact hn.ge.trans (Nat.add_le_add_right hr _)

theorem traceless_kernel {A : Family ℂ d m} (hA : ∀ j, (A j).IsHermitian)
    (hm : m + 1 < d * d) :
    ∃ X : Mat d, X ≠ 0 ∧ X.IsHermitian ∧ X.trace = 0 ∧ linearMeasurement A X = 0 := by
  have hd := augmented_nullity A
  have hp : 0 < Module.finrank ℝ (LinearMap.ker (augmented A)) := by omega
  let _ := Module.finrank_pos_iff.mp hp
  obtain ⟨z, hz⟩ := exists_ne (0 : LinearMap.ker (augmented A))
  refine ⟨hermitize d z.val, ?_, hermitize_hermitian _, augmented_kernel hA z.property⟩
  intro he
  exact hz (Subtype.ext (hermitize_injective (he.trans (map_zero (hermitize d)).symm)))

/-- Simultaneous unitary coordinates. -/
def rotate (U : unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℂ _ U (diagonal (Complex.ofReal ∘ f))

theorem rotate_trace (U : unitaryGroup (Fin d) ℂ) (f g : Fin d → ℝ) :
    (trace (rotate U f * rotate U g)).re = ∑ i, f i * g i := by
  rw [rotate, rotate, ← map_mul, diagonal_mul_diagonal,
    Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, trace_diagonal]
  simp only [Function.comp_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ofReal_re]

theorem spectral (X : Mat d) (h : X.IsHermitian) :
    X = rotate h.eigenvectorUnitary h.eigenvalues := h.spectral_theorem

theorem spectral_trace {X : Mat d} (h : X.IsHermitian) (ht : X.trace = 0) :
    ∑ i, h.eigenvalues i = 0 := by
  rw [h.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_eq_zero] at ht
  exact ht

/-- Retain just two coordinates of the spectrum. -/
def pick (f : Fin d → ℝ) (i j : Fin d) : Fin d → ℝ :=
  Pi.single i (f i) + Pi.single j (f j)

theorem pick_cone (U : unitaryGroup (Fin d) ℂ) (f : Fin d → ℝ)
    {i j : Fin d} (hs : f i * f j ≤ 0) :
    rotate U (pick f i j) ∈ differenceCone ℂ d := by
  have hd : diagonal (Complex.ofReal ∘ pick f i j) =
      Matrix.single i i (f i : ℂ) + Matrix.single j j (f j : ℂ) := by
    rw [← diagonal_single, ← diagonal_single, diagonal_add]
    congr 1
    funext k
    simp [pick, Pi.single_apply, apply_ite Complex.ofReal]
  obtain ⟨u,v,he⟩ := Three.two_entries (𝕜 := ℂ) i j hs
  rw [rotate, hd.trans he, Unitary.conjStarAlgAut_apply, mul_sub, sub_mul]
  refine ⟨U *ᵥ u, U *ᵥ v, ?_⟩
  simp only [lift, mul_vecMulVec, vecMulVec_mul, star_eq_conjTranspose, star_mulVec]

theorem pick_inner (f : Fin d → ℝ) (i j : Fin d) :
    (∑ k, f k * pick f i j k) = (f i)^2 + (f j)^2 := by
  simp [pick, Pi.single_apply, mul_add, mul_ite, Finset.sum_add_distrib, sq]

theorem pick_square (f : Fin d → ℝ) {i j : Fin d} (hne : i ≠ j) :
    (∑ k, pick f i j k * pick f i j k) = (f i)^2 + (f j)^2 := by
  rw [← pick_inner]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k = i
  · subst k
    simp [pick, hne]
  by_cases hj : k = j
  · subst k
    simp [pick, hi]
  simp [pick, hi, hj]

theorem frob_sub {X H : Mat d} (hx : X.IsHermitian) (hh : H.IsHermitian) (t : ℝ) :
    frob (X - t • H) = frob X - 2*t*(trace (X * H)).re + t^2 * frob H := by
  rw [frob_trace (hx.sub (hh.smul (IsSelfAdjoint.all _))), frob_trace hx, frob_trace hh]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
    Complex.real_smul, sub_re, ofReal_re, mul_re, mul_im, ofReal_im, zero_mul,
    trace_mul_comm H X]
  ring

theorem energy_sub {A : Family ℂ d m} {X : Mat d} (hk : linearMeasurement A X = 0)
    (H : Mat d) (t : ℝ) : energy A (X - t • H) = t^2 * energy A H := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : trace (A j * X) = 0 := congrFun hk j
  rw [mul_sub, Matrix.mul_smul, trace_sub, hj, zero_sub, normSq_neg, trace_smul,
    Complex.real_smul, normSq_mul, normSq_ofReal, sq]

/-- Strictly positive and negative endpoints of the spectrum. -/
structure Extremes (f : Fin d → ℝ) (i j : Fin d) : Prop where
  pos : 0 < f i
  neg : f j < 0
  upper : ∀ k, f k ≤ f i
  lower : ∀ k, f j ≤ f k

theorem extrema {f : Fin d → ℝ} (h : ∑ i, f i = 0) (hne : f ≠ 0) :
    ∃ i j, Extremes f i j := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  have hp : (Finset.univ : Finset (Fin d)).Nonempty := ⟨r, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ f hp
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image _ f hp
  refine ⟨i, j, ?_, ?_, fun k => hi k (Finset.mem_univ _), fun k => hj k (Finset.mem_univ _)⟩
  · by_contra! ht
    have hz := (Finset.sum_eq_zero_iff_of_nonpos
      (fun k hk => (hi k hk).trans ht)).mp h
    exact hr (hz r (Finset.mem_univ _))
  · by_contra! ht
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => ht.trans (hj k hk))).mp h
    exact hr (hz r (Finset.mem_univ _))

theorem Extremes.ne {f : Fin d → ℝ} {i j : Fin d} (h : Extremes f i j) :
    i ≠ j := by
  rintro rfl
  exact (not_lt_of_ge h.pos.le) h.neg

theorem Extremes.mass_pos {f : Fin d → ℝ} {i j : Fin d} (h : Extremes f i j) :
    0 < f i ^ 2 + f j ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos h.pos) (sq_nonneg _)

theorem variance_balance {f : Fin d → ℝ} (ht : ∑ i, f i = 0) (i j : Fin d) :
    d / 2 * (f i ^ 2 + f j ^ 2) - ∑ k, f k * f k =
      d / 2 * (f i + f j)^2 + ∑ k, (f i - f k) * (f k - f j) := by
  have hh (k : Fin d) :
      (f i - f k) * (f k - f j) = (f i + f j) * f k - f i * f j - f k * f k := by
    ring
  simp only [hh, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem Extremes.bound {f : Fin d → ℝ} {i j : Fin d} (h : Extremes f i j)
    (ht : ∑ k, f k = 0) :
    ∑ k, f k * f k ≤ d / 2 * (f i ^ 2 + f j ^ 2) := by
  rw [← sub_nonneg, variance_balance ht]
  apply add_nonneg (by positivity)
  exact Finset.sum_nonneg (fun k _ =>
    mul_nonneg (sub_nonneg.mpr (h.upper k)) (sub_nonneg.mpr (h.lower k)))

theorem Extremes.rigid {f : Fin d → ℝ} {i j : Fin d} (h : Extremes f i j)
    (ht : ∑ k, f k = 0) (he : d / 2 * (f i ^ 2 + f j ^ 2) ≤ ∑ k, f k * f k) :
    ∀ k, f k ^ 2 = f i ^ 2 := by
  have h0 := variance_balance ht i j
  rw [sub_eq_zero.mpr (he.antisymm (h.bound ht))] at h0
  have hn (k : Fin d) (_ : k ∈ (Finset.univ : Finset _)) :
      0 ≤ (f i - f k) * (f k - f j) :=
    mul_nonneg (sub_nonneg.mpr (h.upper k)) (sub_nonneg.mpr (h.lower k))
  obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (by positivity)
    (Finset.sum_nonneg hn)).mp h0.symm
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have ha := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by positivity))
  intro k
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp h2 k
      (Finset.mem_univ _)) with hk | hk
  · rw [← sub_eq_zero.mp hk]
  · rw [sub_eq_zero.mp hk, show f j = -f i by linarith, neg_sq]

/-- Keeping the two extreme eigenvalues produces an element of the
difference cone. Shifting by a kernel element costs no output energy. -/
theorem kernel_constraint {A : Family ℂ d m} {X : Mat d} (hx : X.IsHermitian)
    (hk : linearMeasurement A X = 0) (hc : Contractive A)
    {c : ℝ} (hs : Stable A c) {i j : Fin d} (he : Extremes hx.eigenvalues i j) (t : ℝ) :
    (t^2*c + 2*t - t^2) * (hx.eigenvalues i ^ 2 + hx.eigenvalues j ^ 2) ≤
      ∑ k, hx.eigenvalues k * hx.eigenvalues k := by
  let f := hx.eigenvalues
  let U := hx.eigenvectorUnitary
  let H := rotate U (pick f i j)
  have hX : X = rotate U f := spectral X hx
  have hcone : H ∈ differenceCone ℂ d :=
    pick_cone U f (mul_nonpos_of_nonneg_of_nonpos he.pos.le he.neg.le)
  have hh := differenceCone_hermitian hcone
  have h1 : frob H = f i ^ 2 + f j ^ 2 := by
    rw [frob_trace hh, rotate_trace, pick_square f he.ne]
  have h2 : (trace (X * H)).re = f i ^ 2 + f j ^ 2 := by
    rw [hX, rotate_trace, pick_inner]
  have h3 : frob X = ∑ k, f k * f k := by
    rw [frob_trace hx, hX, rotate_trace]
  have h4 := hc (X - t • H) (hx.sub (hh.smul (IsSelfAdjoint.all _)))
  rw [energy_sub hk, frob_sub hx hh, h1, h2, h3] at h4
  have h5 := mul_le_mul_of_nonneg_left (hs H hcone) (sq_nonneg t)
  rw [h1] at h5
  change (t^2*c + 2*t - t^2) * (f i ^ 2 + f j ^ 2) ≤ ∑ k, f k * f k
  linear_combination h4 + h5

theorem universal_bound {A : Family ℂ d m} (hA : ∀ j, (A j).IsHermitian)
    (hm : m + 1 < d * d) (hc : Contractive A) {c : ℝ} (hs : Stable A c) :
    c ≤ 1 - 2 / (d : ℝ) := by
  obtain ⟨X, hn, hx, ht, hk⟩ := traceless_kernel hA hm
  have hz := spectral_trace hx ht
  obtain ⟨i,j,he⟩ := extrema hz (mt hx.eigenvalues_eq_zero_iff.mp hn)
  have h1 := kernel_constraint hx hk hc hs he (d / 2)
  have h2 := (mul_le_mul_iff_left₀ he.mass_pos).mp (h1.trans (he.bound hz))
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
  field_simp
  apply (mul_le_mul_iff_left₀ hd).mp
  linarith

/-- Equality forces a scalar square on every nonzero traceless kernel
element. In particular, all its singular values coincide. -/
theorem scalar_square {A : Family ℂ d m} (hc : Contractive A)
    (hs : Stable A (1 - 2 / (d : ℝ))) {X : Mat d}
    (hx : X.IsHermitian) (ht : X.trace = 0) (hk : linearMeasurement A X = 0)
    (hn : X ≠ 0) : ∃ a : ℝ, 0 < a ∧ X * X = (a : ℂ) • (1 : Mat d) := by
  have hz := spectral_trace hx ht
  obtain ⟨i,j,he⟩ := extrema hz (mt hx.eigenvalues_eq_zero_iff.mp hn)
  have h1 := kernel_constraint hx hk hc hs he (d / 2)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h2 : ((d : ℝ)/2)^2*(1 - 2 / (d : ℝ)) + 2*(d/2) - (d/2)^2 = (d : ℝ)/2 := by
    field_simp
    ring
  rw [h2] at h1
  have hr := he.rigid hz h1
  let a := hx.eigenvalues i ^ 2
  let D : Mat d := diagonal (Complex.ofReal ∘ hx.eigenvalues)
  have hD : D * D = (a : ℂ) • (1 : Mat d) := by
    unfold D
    rw [diagonal_mul_diagonal]
    ext k l
    by_cases h : k = l
    · subst l
      simp only [diagonal_apply_eq, Function.comp_apply, ← sq, ← ofReal_pow, hr k,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, a]
    · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  refine ⟨a, sq_pos_of_pos he.pos, ?_⟩
  conv_lhs =>
    rw [spectral X hx, rotate, ← map_mul, hD, map_smul, map_one]

/-- The ten Pauli rows solve the normalized worst-case stability
optimization on four complex coordinates. -/
theorem normalized_optimal :
    (∀ j, (normalized j).IsHermitian) ∧ Contractive normalized ∧
    Stable normalized (1 / 2) ∧
    ∀ (A : Family ℂ 4 10), (∀ j, (A j).IsHermitian) → Contractive A →
      ∀ c, Stable A c → c ≤ 1 / 2 := by
  refine ⟨normalized_hermitian, normalized_contractive, normalized_stable, ?_⟩
  intro A hA hc c hs
  have h := universal_bound hA (by decide) hc hs
  norm_num at h ⊢
  linarith

end FR11.Stability
