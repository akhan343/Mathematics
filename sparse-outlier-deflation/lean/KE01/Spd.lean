import KE01.ScheduleWork

/-! # A symmetric preconditioner for the positive definite case

Given a fixed relative-order approximation Q to (A² + h² I)⁻¹,
average QB and BQ with B = A + hI. Commutation with A is used for
the exact inverse alone. Polarization handles the error of the actual
approximation, which need not commute with A. -/

noncomputable section
open Matrix Finset
namespace KE01.Spd
open KE01.Power KE01.Refine

variable {n j L : ℕ} {A Q : Mat n} {h t θ : ℝ}

/-- The positive shift of the original matrix. -/
def shifted (A : Mat n) (h : ℝ) := A + h • (1 : Mat n)

/-- The matrix handled by the singular-value chain. -/
def regular (A : Mat n) (h : ℝ) := Switch.primal A (h^2)

/-- The proposed SPD preconditioner. -/
def symmetrize (A Q : Mat n) (h : ℝ) :=
  ((1:ℝ)/2) • (Q * shifted A h + shifted A h * Q)

theorem regular_eq (ha : A.PosDef) (h : ℝ) :
    regular A h = A^2 + h^2 • (1 : Mat n) := by
  have hs := (isHermitian_iff_isSymm.mp ha.isHermitian).eq
  rw [regular, Switch.primal, hs, sq A]

theorem shifted_pos (ha : A.PosDef) (hh : 0 < h) : (shifted A h).PosDef :=
  ha.add (PosDef.one.smul hh)

theorem regular_pos (A : Mat n) (hh : 0 < h) : (regular A h).PosDef :=
  Switch.primal_pos _ (by positivity)

theorem shifted_form (A : Mat n) (h : ℝ) (x : Vec n) :
    x ⬝ᵥ (shifted A h *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + h * len2 x := by
  rw [shifted,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul]
  rfl

theorem symmetric (ha : A.PosDef) (hq : Qᵀ = Q) (h : ℝ) :
    (symmetrize A Q h)ᵀ = symmetrize A Q h := by
  have hs := (isHermitian_iff_isSymm.mp ha.isHermitian).eq
  simp only [symmetrize,shifted,transpose_smul,transpose_add,transpose_mul,hq,hs,transpose_one,
    add_comm (Q * (A + h • (1 : Mat n)))]

theorem symmetric_form (ha : A.PosDef) (hq : Qᵀ = Q) (h : ℝ) (x : Vec n) :
    x ⬝ᵥ (symmetrize A Q h *ᵥ x) = x ⬝ᵥ (Q *ᵥ (shifted A h *ᵥ x)) := by
  have hs : (shifted A h)ᵀ = shifted A h := by
    simp [shifted, (isHermitian_iff_isSymm.mp ha.isHermitian).eq]
  have he : x ⬝ᵥ ((shifted A h * Q) *ᵥ x) = x ⬝ᵥ ((Q * shifted A h) *ᵥ x) := by
    simpa only [transpose_mul, hs, hq] using dotProduct_transpose_mulVec (Q * shifted A h) x x
  rw [symmetrize,smul_mulVec,add_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_add,he,
    ← mulVec_mulVec]
  ring

section
variable (ha : A.PosDef)

theorem shifted_coeff (h : ℝ) (x : Vec n) (i : Fin n) :
    coeff ha (shifted A h *ᵥ x) i =
      (ha.isHermitian.eigenvalues i + h) * coeff ha x i := by
  rw [coeff_eq, shifted, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul, ← coeff_eq ha, ← coeff_eq ha, coeff_apply]
  ring

theorem regular_coeff (h : ℝ) (x : Vec n) (i : Fin n) :
    coeff ha (regular A h *ᵥ x) i =
      (ha.isHermitian.eigenvalues i ^ 2 + h^2) * coeff ha x i := by
  rw [coeff_eq, regular_eq ha, add_mulVec, sq A, ← mulVec_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul, ← coeff_eq ha, ← coeff_eq ha,
    coeff_apply, coeff_apply]
  ring

theorem shifted_inv_coeff (hh : 0 < h) (x : Vec n) (i : Fin n) :
    coeff ha ((shifted A h)⁻¹ *ᵥ x) i = coeff ha x i / (ha.isHermitian.eigenvalues i+h) := by
  have hp := ha.eigenvalues_pos i
  rw [eq_div_iff (by positivity), mul_comm, ← shifted_coeff ha h _ i]
  rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (shifted_pos ha hh).isUnit),
    one_mulVec]

theorem regular_inv_coeff (hh : 0 < h) (x : Vec n) (i : Fin n) :
    coeff ha ((regular A h)⁻¹ *ᵥ x) i =
      coeff ha x i / (ha.isHermitian.eigenvalues i^2+h^2) := by
  rw [eq_div_iff (by positivity), mul_comm, ← regular_coeff ha h _ i,
    mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (regular_pos A hh).isUnit),
    one_mulVec]

end

private theorem scalar {a : ℝ} (ha : 0 < a) (hh : 0 < h) (v : ℝ) :
    v * (v/(a+h)) ≤ v * ((a+h)*v/(a^2+h^2)) ∧
    v * ((a+h)*v/(a^2+h^2)) ≤ 2*(v*(v/(a+h))) ∧
    h^2*(v*(v/(a^2+h^2))) ≤ v^2 ∧
    (a+h)*v*((a+h)*v/(a^2+h^2)) ≤ 2*v^2 := by
  have h₁ : a^2+h^2 ≤ (a+h)^2 := by nlinarith
  have h₂ : (a+h)^2 ≤ 2*(a^2+h^2) := by nlinarith [sq_nonneg (a-h)]
  have h₃ : h^2 ≤ a^2+h^2 := le_add_of_nonneg_left (sq_nonneg _)
  have he := sq_nonneg v
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right h₁ he]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right h₂ he]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right h₃ he]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right h₂ he]

/-- The exact inverse comparison and the two terms needed for polarization. -/
theorem exact_comparison (ha : A.PosDef) (hh : 0 < h) (x : Vec n) :
    let B := shifted A h
    let D := (regular A h)⁻¹
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (D *ᵥ (B *ᵥ x)) ∧
    x ⬝ᵥ (D *ᵥ (B *ᵥ x)) ≤ 2*(x ⬝ᵥ (B⁻¹ *ᵥ x)) ∧
    h^2 * (x ⬝ᵥ (D *ᵥ x)) ≤ len2 x ∧
    (B *ᵥ x) ⬝ᵥ (D *ᵥ (B *ᵥ x)) ≤ 2*len2 x := by
  intro B D
  have h₁ (i : Fin n) := scalar (ha.eigenvalues_pos i) hh (coeff ha x i)
  have hd (y z : Vec n) : y ⬝ᵥ z = ∑ i, coeff ha y i * coeff ha z i :=
    (coeff_dot ha y z).symm
  rw [hd x (B⁻¹ *ᵥ x), hd x (D *ᵥ (B *ᵥ x)), hd x (D *ᵥ x),
    hd (B *ᵥ x) (D *ᵥ (B *ᵥ x)), ← coeff_len ha x]
  simp only [D, B, shifted_inv_coeff ha hh, regular_inv_coeff ha hh, shifted_coeff,
    Finset.mul_sum]
  exact ⟨sum_le_sum fun i _ => (h₁ i).1, sum_le_sum fun i _ => (h₁ i).2.1,
    sum_le_sum fun i _ => (h₁ i).2.2.1, sum_le_sum fun i _ => (h₁ i).2.2.2⟩

private theorem symm_dot {M : Mat n} (hs : Mᵀ = M) (x y : Vec n) :
    y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  simpa only [hs] using dotProduct_transpose_mulVec M y x

/-- The error need not commute with the shifted matrix. -/
theorem polarization {M : Mat n} (hm : M.PosDef) (hh : 0 < h)
    (hq : Accurate M Q θ) (x y : Vec n) :
    2*h * |x ⬝ᵥ ((Q-M⁻¹) *ᵥ y)| ≤
      θ * (h^2 * (x ⬝ᵥ (M⁻¹ *ᵥ x)) + y ⬝ᵥ (M⁻¹ *ᵥ y)) := by
  have hd : M⁻¹ᵀ = M⁻¹ := (isHermitian_iff_isSymm.mp hm.inv.isHermitian).eq
  have he : (Q-M⁻¹)ᵀ = Q-M⁻¹ := by rw [transpose_sub, hq.1, hd]
  have h₁ := abs_le.mp (hq.2 (h • x + y))
  have h₂ := abs_le.mp (hq.2 (h • x - y))
  simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    symm_dot hd x y, symm_dot he x y] at h₁ h₂
  rw [← abs_of_pos (by positivity : 0 < 2*h), ← abs_mul, abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem perturbation (ha : A.PosDef) (hh : 0 < h) (ht : 0 ≤ θ)
    (hq : Accurate (regular A h) Q θ) (x : Vec n) :
    2*h * |x ⬝ᵥ ((Q-(regular A h)⁻¹) *ᵥ (shifted A h *ᵥ x))| ≤ 3*θ*len2 x := by
  obtain ⟨_,_,h₁,h₂⟩ := exact_comparison ha hh x
  refine (polarization (regular_pos A hh) hh hq x (shifted A h *ᵥ x)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ht]

/-- The eigenvalue interval uses the singular spectrum already present
in KE-01. In particular every eigenvalue of a normalized input is at most n. -/
theorem eigen_bounds (ha : A.PosDef) (hn : Normalized A) (i : Fin n) :
    sv A (n-1) ≤ ha.isHermitian.eigenvalues i ∧ ha.isHermitian.eigenvalues i ≤ n := by
  let v := (ha.isHermitian.eigenvectorBasis i).ofLp
  have hv := eigen_unit ha i
  have he : len2 (A *ᵥ v) = ha.isHermitian.eigenvalues i ^ 2 := by
    unfold v
    rw [ha.isHermitian.mulVec_eigenvectorBasis]
    simp only [len2,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hv ⊢
    rw [hv]
    ring
  have hl := min_bound A v
  have hu := max_bound A v
  rw [he,hv,mul_one] at hl hu
  have hp := (ha.eigenvalues_pos i).le
  exact ⟨(sq_le_sq₀ (sv_nn _ _) hp).mp hl,
    ((sq_le_sq₀ hp (sv_nn _ _)).mp hu).trans (normalized_bounds hn).2⟩

theorem shifted_lower (ha : A.PosDef) (hn : Normalized A) (hh : 0 < h) (x : Vec n) :
    len2 x ≤ ((n:ℝ)+h) * (x ⬝ᵥ ((shifted A h)⁻¹ *ᵥ x)) := by
  rw [← coeff_len ha x, ← coeff_dot ha x, dotProduct, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [shifted_inv_coeff ha hh]
  have hp := ha.eigenvalues_pos i
  have hu := (eigen_bounds ha hn i).2
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (coeff ha x i))]

/-- Positive definiteness and the interval for arbitrary inverse errors
that are sufficiently small for the normalized input and shift. -/
theorem comparison (ha : A.PosDef) (hn : Normalized A) (hh : 0 < h) (ht : 0 ≤ θ)
    (hsmall : 3*θ*((n:ℝ)+h) ≤ h) (hq : Accurate (regular A h) Q θ) :
    (symmetrize A Q h).PosDef ∧ Interval (shifted A h) (symmetrize A Q h) (1/2) 4 := by
  have hb := shifted_pos ha hh
  have hi : Interval (shifted A h) (symmetrize A Q h) (1/2) 4 := by
    intro x
    have hnon : 0 ≤ x ⬝ᵥ ((shifted A h)⁻¹ *ᵥ x) := by
      simpa using hb.inv.posSemidef.dotProduct_mulVec_nonneg x
    have he : |x ⬝ᵥ ((Q-(regular A h)⁻¹) *ᵥ (shifted A h *ᵥ x))| ≤
        1/2 * (x ⬝ᵥ ((shifted A h)⁻¹ *ᵥ x)) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*h)
      refine (perturbation ha hh ht hq x).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hsmall hnon,
        mul_le_mul_of_nonneg_left (shifted_lower ha hn hh x) (by positivity : 0 ≤ 3*θ)]
    rw [sub_mulVec,dotProduct_sub,abs_le] at he
    rw [symmetric_form ha hq.1]
    obtain ⟨h₁,h₂,_,_⟩ := exact_comparison ha hh x
    constructor <;> linarith only [he.1,he.2,h₁,h₂,hnon]
  refine ⟨PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (symmetric ha hq.1 h)) ?_,hi⟩
  intro x hx
  have hp : 0 < x ⬝ᵥ ((shifted A h)⁻¹ *ᵥ x) := by
    simpa using hb.inv.dotProduct_mulVec_pos hx
  simpa using lt_of_lt_of_le (by positivity) (hi x).1

theorem sqrt_scale (n j : ℕ) : Real.sqrt (scale n j) = (n:ℝ) / 2^j := by
  rw [scale,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by positivity),
    show (4:ℝ) = 2^2 by norm_num, ← pow_mul,Nat.mul_comm 2 j,pow_mul,
    Real.sqrt_sq (by positivity)]

theorem scale_small (hL : 1 ≤ L) (hj : j ≤ L) (hh : Real.sqrt (scale n j) ≤ h) :
    3*(1/(2:ℝ)^(200*L))*((n:ℝ)+h) ≤ h := by
  have hp : 0 ≤ h := (Real.sqrt_nonneg _).trans hh
  rw [sqrt_scale,div_le_iff₀ (by positivity)] at hh
  have ht : (n:ℝ) ≤ h*2^L :=
    hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hp)
  have he : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  have h₁ : (8:ℝ)*2^L ≤ 2^(200*L) := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← mul_div_assoc, div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [ht,mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left he hp,mul_nonneg hp (by positivity : (0:ℝ) ≤ 2^L)]

/-- The high-accuracy singular-value solver of the chain at shift h²
suffices whenever h is at least the current trial's singular scale. -/
theorem spd_bound (ha : A.PosDef) (hn : Normalized A) (hL : 1 ≤ L) (hj : j ≤ L)
    (hh : Real.sqrt (scale n j) ≤ h)
    (hq : Accurate (Switch.primal A (h^2)) Q (1/2^(200*L))) :
    (symmetrize A Q h).PosDef ∧ Interval (shifted A h) (symmetrize A Q h) (1/2) 4 := by
  obtain ⟨i,_⟩ := hn.2
  have hp := (Real.sqrt_pos.mpr (scale_pos (Nat.zero_lt_of_lt i.isLt) j)).trans_le hh
  exact comparison ha hn hp (by positivity) (scale_small hL hj hh) hq

/-! ## The final comparison -/

theorem transfer {G B Z : Mat n} {g : ℝ} (hg : G.PosDef) (hb : B.PosDef) (hc : 0 < g)
    (hi : Interval B Z (1/2) 4)
    (h : ∀ x, x ⬝ᵥ (G *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) ∧
      x ⬝ᵥ (B *ᵥ x) ≤ g * (x ⬝ᵥ (G *ᵥ x))) :
    Interval G Z (1/(2*g)) 4 := by
  intro x
  constructor
  · refine le_trans ?_ (hi x).1
    have hu := order_inverse hb hg hc (fun y => (h y).2) x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith only [hu]
  · refine (hi x).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [one_mul] using
      order_inverse hg hb (by norm_num : (0:ℝ)<1) (fun y => by simpa using (h y).1) x

theorem smaller_shift {Z : Mat n} (ha : A.PosDef) (ht : 0 < t) (hth : t ≤ h)
    (hi : Interval (shifted A h) Z (1/2) 4) :
    Interval (shifted A t) Z (1/(2*(h/t))) 4 := by
  have hh := ht.trans_le hth
  refine transfer (shifted_pos ha ht) (shifted_pos ha hh) (by positivity) hi ?_
  intro x
  rw [shifted_form,shifted_form]
  have hpos : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using ha.posSemidef.dotProduct_mulVec_nonneg x
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hth (len2_nonneg x)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right hth hpos]

theorem form_lower (ha : A.PosDef) (hn : Normalized A) (ht : t ≤ sv A (n-1)) (x : Vec n) :
    t*len2 x ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [← coeff_len ha x, ← coeff_dot ha x, dotProduct, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_apply, mul_left_comm (coeff ha x i), ← sq]
  exact mul_le_mul_of_nonneg_right (ht.trans (eigen_bounds ha hn i).1) (sq_nonneg _)

theorem unshifted {Z : Mat n} (ha : A.PosDef) (hn : Normalized A)
    (ht : 0 < t) (hth : t ≤ h) (hmin : t ≤ sv A (n-1))
    (hi : Interval (shifted A h) Z (1/2) 4) :
    Interval A Z (1/(4*(h/t))) 4 := by
  have hh := ht.trans_le hth
  rw [show 4*(h/t) = 2*(2*h/t) by ring]
  refine transfer ha (shifted_pos ha hh) (by positivity) hi ?_
  intro x
  have hpos : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using ha.posSemidef.dotProduct_mulVec_nonneg x
  rw [shifted_form]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hh.le (len2_nonneg x))
  · rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right hth hpos,
      mul_le_mul_of_nonneg_left (form_lower ha hn hmin x) hh.le]

/-! ## From the energy error to the original relative residual -/

theorem image_bounds (ha : A.PosDef) (hn : Normalized A) (ht : t ≤ sv A (n-1)) (x : Vec n) :
    t*(x ⬝ᵥ (A *ᵥ x)) ≤ len2 (A *ᵥ x) ∧ len2 (A *ᵥ x) ≤ n*(x ⬝ᵥ (A *ᵥ x)) := by
  rw [← coeff_len ha, ← coeff_dot ha x, dotProduct, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [coeff_apply]
    have hp := mul_nonneg (ha.eigenvalues_pos i).le (sq_nonneg (coeff ha x i))
    linarith only [mul_le_mul_of_nonneg_right (ht.trans (eigen_bounds ha hn i).1) hp]
  · refine sum_le_sum fun i _ => ?_
    rw [coeff_apply]
    have hp := mul_nonneg (ha.eigenvalues_pos i).le (sq_nonneg (coeff ha x i))
    linarith only [mul_le_mul_of_nonneg_right (eigen_bounds ha hn i).2 hp]

theorem physical_residual (ha : A.PosDef) (hn : Normalized A)
    (ht : 0 < t) (hmin : t ≤ sv A (n-1)) (hθ : 0 < θ) (hq : Accurate A Q θ) (b : Vec n) :
    len2 (A *ᵥ (Q *ᵥ b) - b) ≤ θ^2 * ((n:ℝ)/t) * len2 b := by
  let e := (Q-A⁻¹) *ᵥ b
  have he : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp ha.isUnit),one_mulVec]
  have h₁ := (image_bounds ha hn hmin (A⁻¹ *ᵥ b)).1
  rw [he, dotProduct_comm] at h₁
  have h₂ : e ⬝ᵥ (A *ᵥ e) ≤ θ^2 * (b ⬝ᵥ (A⁻¹ *ᵥ b)) :=
    Stack.energy_error ha hq.1 hθ hq.2 b
  have h₃ : A *ᵥ (Q *ᵥ b) - b = A *ᵥ e := by unfold e; rw [sub_mulVec,mulVec_sub,he]
  rw [h₃]
  refine (image_bounds ha hn hmin e).2.trans ?_
  refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div, le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ θ^2 * (n:ℝ) by positivity)]

theorem root_pos (hn : Normalized A) (j : ℕ) : 0 < Real.sqrt (scale n j) := by
  obtain ⟨i,_⟩ := hn.2
  exact Real.sqrt_pos.mpr (scale_pos (Nat.zero_lt_of_lt i.isLt) j)

theorem error_tolerance {ε : ℝ} (hn : 0 < n) (he : 0 < ε) (he' : ε < 1/2) (j : ℕ) :
    let L := budget n j ε
    (1/(2:ℝ)^(200*L))^2 * ((n:ℝ)/Real.sqrt (scale n j)) ≤ ε^2 := by
  intro L
  let r := Cubic.doublings n ε
  have hd : 1/(2:ℝ)^r ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (show (1:ℝ) ≤ n by exact_mod_cast hn).trans (Cubic.doubling_spec hn he he').1
  have hj : j + 2*r ≤ 200*L*2 := by unfold L r budget; omega
  rw [sqrt_scale,div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd 2)
  rw [div_pow,div_pow, one_pow, div_mul_eq_mul_div, one_mul,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_mul,← pow_mul,Nat.mul_comm r 2,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hj

/-- The additional cost outside the two calls to the supplied inverse
kernel is two sparse matvecs, two shifts, one average and its scalar. -/
def symKernel (A : Mat n) (h : ℝ) (q : Vec n → Work (Vec n)) (x : Vec n) : Work (Vec n) :=
  let a := mv A x
  let u := q (a.val + h • x)
  let v := q x
  let b := mv A v.val
  ⟨((1:ℝ)/2) • (u.val + (b.val + h • v.val)),
    a.ops + u.ops + v.ops + b.ops + 6*n + 1⟩

theorem symKernel_spec {q : Vec n → Work (Vec n)} (A : Mat n) (h : ℝ)
    (hv : ∀ x, (q x).val = Q *ᵥ x) (x : Vec n) :
    (symKernel A h q x).val = symmetrize A Q h *ᵥ x := by
  simp only [symKernel, symmetrize, shifted, mv_val, hv, smul_mulVec, add_mulVec,
    ← mulVec_mulVec, one_mulVec]

theorem symKernel_cost {q : Vec n → Work (Vec n)} {cq : ℕ} (A : Mat n) (h : ℝ)
    (hc : ∀ x, (q x).ops ≤ cq) (x : Vec n) :
    (symKernel A h q x).ops ≤ 2*cq + 4*nnz A + 6*n + 1 := by
  simp only [symKernel,mv_ops,mv_val]
  have h₁ := hc (A *ᵥ x + h • x)
  have h₂ := hc x
  omega

theorem final_endpoints (ht : 0 < t) (hth : t ≤ h) :
    0 < 1/(4*(h/t)) ∧ 1/(4*(h/t)) ≤ 4 := by
  have hh := ht.trans_le hth
  have hg : 1 ≤ h/t := (le_div_iff₀ ht).mpr (by simpa using hth)
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [hg]

theorem final_length (ht : 0 < t) (hth : t ≤ h) (hL : 1 ≤ L) :
    ((degree (1/(4*(h/t))) 4 L + 1 : ℕ) : ℝ) ≤ 1601*(L:ℝ)*Real.sqrt (h/t) := by
  obtain ⟨ha,hb⟩ := final_endpoints ht hth
  have he := (degree_bounds ha hb L).2
  have hg : 1 ≤ h/t := (le_div_iff₀ ht).mpr (by simpa using hth)
  have hh := ht.trans_le hth
  rw [show 4/(1/(4*(h/t))) = (4:ℝ)^2*(h/t) by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)] at he
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₂ := one_le_mul_of_one_le_of_one_le h₁ (Real.one_le_sqrt.mpr hg)
  push_cast
  linarith only [he,h₂]

/-- Final solve with h ≥ t. The degree is selected by the doubling test
in Refine.rounds_le and the iteration charge uses the actual sparse input. -/
def solveKernel (A : Mat n) (q : Vec n → Work (Vec n)) (h t : ℝ) (L : ℕ) (b : Vec n) :=
  let a := 1/(4*(h/t))
  kernel (mv A) (symKernel A h q) a 4 (degree a 4 L) b

theorem solve_at_scale {ε : ℝ} {q : Vec n → Work (Vec n)} {cq : ℕ}
    (ha : A.PosDef) (hn : Normalized A) (he : 0 < ε) (he' : ε < 1/2)
    (ht : Real.sqrt (scale n j) ≤ h) (hmin : scale n j ≤ sv A (n-1)^2)
    (hq : Accurate (Switch.primal A (h^2)) Q (1/2^(200*budget n j ε)))
    (hv : ∀ x, (q x).val = Q *ᵥ x) (hc : ∀ x, (q x).ops ≤ cq) (b : Vec n) :
    let t := Real.sqrt (scale n j)
    let L := budget n j ε
    let out := solveKernel A q h t L b
    len2 (A *ᵥ out.val - b) ≤ ε^2*len2 b ∧
    (out.ops:ℝ) ≤ 1601*(L:ℝ)*Real.sqrt (h/t) * ((2*cq+6*nnz A+22*n+33 : ℕ):ℝ) := by
  intro t L out
  have hp : 0 < t := root_pos hn j
  obtain ⟨i,_⟩ := hn.2
  have hn' := Nat.zero_lt_of_lt i.isLt
  have hL : 1 ≤ L := (budget_spec hn' j he he').1
  have hj : j ≤ L := by unfold L budget; omega
  have hsmall : t ≤ sv A (n-1) := (Real.sqrt_le_iff).mpr ⟨sv_nn _ _,hmin⟩
  obtain ⟨hz,hi⟩ := spd_bound ha hn hL hj ht hq
  have hu := unshifted ha hn hp ht hsmall hi
  obtain ⟨h₁,h₂⟩ := final_endpoints hp ht
  let a := 1/(4*(h/t))
  let m := degree a 4 L
  let Z := symmetrize A Q h
  have hacc : Accurate A (op A Z a 4 m) (1/2^(200*L)) :=
    accurate ha hz h₁ h₂ hu hL (degree_bounds h₁ h₂ L).1
  have hval : out.val = op A Z a 4 m *ᵥ b :=
    kernel_spec h₁ h₂ (mv_val A) (symKernel_spec A h hv) b
  constructor
  · rw [hval]
    have hθ : 0 < (1:ℝ)/2^(200*L) := by positivity
    refine (physical_residual ha hn hp hsmall hθ hacc b).trans ?_
    exact mul_le_mul_of_nonneg_right (error_tolerance hn' he he' j) (len2_nonneg b)
  · have hw : out.ops ≤ (m+1)*(2*cq+6*nnz A+22*n+33) := by
      have h₀ (y : Vec n) : (mv A y).ops ≤ 2*nnz A := (mv_ops A y).le
      refine (kernel_cost (a := a) (b := 4) (m := m) h₀ (symKernel_cost A h hc) b).trans ?_
      exact Nat.mul_le_mul_left _ (by omega)
    refine (Nat.cast_le (α := ℝ) |>.mpr hw).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (final_length hp ht hL) (Nat.cast_nonneg _)

/-- Substituting the chain's λ₀ = 16κ²s makes the last-stage multiplier
linear in √κ. The inverse at λ₀ and its application cost are inputs to
this composition lemma. -/
theorem chain_solve {κ ε : ℝ} {q : Vec n → Work (Vec n)} {cq : ℕ}
    (ha : A.PosDef) (hn : Normalized A) (he : 0 < ε) (he' : ε < 1/2)
    (hκ : 1 ≤ κ) (hmin : scale n j ≤ sv A (n-1)^2)
    (hq : Accurate (Switch.primal A (16*κ^2*scale n j)) Q (1/2^(200*budget n j ε)))
    (hv : ∀ x, (q x).val = Q *ᵥ x) (hc : ∀ x, (q x).ops ≤ cq) (b : Vec n) :
    let t := Real.sqrt (scale n j)
    let L := budget n j ε
    let out := solveKernel A q (4*κ*t) t L b
    len2 (A *ᵥ out.val - b) ≤ ε^2*len2 b ∧
    (out.ops:ℝ) ≤ 3202*(L:ℝ)*Real.sqrt κ * ((2*cq+6*nnz A+22*n+33 : ℕ):ℝ) := by
  intro t L out
  have ht : 0 < t := root_pos hn j
  have hh : t ≤ 4*κ*t := le_mul_of_one_le_left ht.le (by linarith)
  have hpos : 0 ≤ scale n j := by unfold scale; positivity
  have heq : (4*κ*t)^2 = 16*κ^2*scale n j := by
    unfold t
    rw [mul_pow, Real.sq_sqrt hpos]
    ring
  rw [← heq] at hq
  obtain ⟨hr,hw⟩ := solve_at_scale ha hn he he' hh hmin hq hv hc b
  refine ⟨hr, hw.trans_eq ?_⟩
  have hroot : Real.sqrt (4*κ*t/t) = 2*Real.sqrt κ := by
    rw [mul_div_cancel_right₀ _ ht.ne', Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  change 1601*(L:ℝ)*Real.sqrt (4*κ*t/t) * _ = _
  rw [hroot]
  ring


/-! ## Detecting the final scale by powering the shifted SPD inverse

A Rayleigh test on A (as opposed to a squared norm of its image)
gives the same advance guarantee. The split at 2/5 controls the inverse
Rayleigh quotient to within the constant needed for this comparison. -/

variable {m : ℕ} {P : Mat n}

/-- A nonzero witness with small (unsquared) Rayleigh quotient. -/
def Check (A : Mat n) (t : ℝ) (y : Vec n) : Prop :=
  y ≠ 0 ∧ y ⬝ᵥ (A *ᵥ y) ≤ 2*t*len2 y

theorem check_sound (ha : A.PosDef) (hn : Normalized A) {y : Vec n} (hy : Check A t y) :
    sv A (n-1)^2 ≤ 4*t^2 := by
  have hpos : 0 < len2 y := lt_of_le_of_ne (len2_nonneg _) fun e =>
    hy.1 (dotProduct_self_eq_zero.mp e.symm)
  have hu := le_of_mul_le_mul_right ((form_lower ha hn le_rfl y).trans hy.2) hpos
  exact (pow_le_pow_left₀ (sv_nn _ _) hu 2).trans_eq (by ring)

theorem shifted_eigenvalue (hA : A.PosDef) (hn : 0 < n) (ht : 0 < t)
    (hsmall : sv A (n-1) ≤ t) (hp : P.PosDef)
    (hl : ∀ x, 49/50*t*(x ⬝ᵥ ((shifted A t)⁻¹ *ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x)) :
    ∃ i, 49/100 ≤ hp.isHermitian.eigenvalues i := by
  let G := shifted A t
  have hg : G.PosDef := shifted_pos hA ht
  obtain ⟨x,hx,ha⟩ := min_direction A hn
  have h₁ := variational hg x x (2*t)
  have h₂ : x ⬝ᵥ (G *ᵥ x) ≤ 2*t := by
    rw [show G = shifted A t from rfl, shifted_form, hx]
    have hsq : (x ⬝ᵥ (A *ᵥ x))^2 ≤ len2 x * len2 (A *ᵥ x) := by
      rw [len2_sum,len2_sum]
      exact sum_mul_sq_le_sq_mul_sq _ _ _
    rw [hx, ha, one_mul] at hsq
    have hb := pow_le_pow_left₀ (sv_nn _ _) hsmall 2
    nlinarith only [hsq,hb,ht]
  have h₃ : 1 ≤ 2*t*(x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
    apply le_of_mul_le_mul_left _ ht
    change x ⬝ᵥ x = 1 at hx
    rw [hx] at h₁
    linarith only [h₁,h₂]
  obtain ⟨i,_,hi⟩ := exists_max_image univ hp.isHermitian.eigenvalues
    ⟨⟨0,hn⟩, mem_univ _⟩
  have h₄ : x ⬝ᵥ (P *ᵥ x) ≤ hp.isHermitian.eigenvalues i := by
    rw [← coeff_dot hp, dotProduct]
    calc
      _ ≤ ∑ j, hp.isHermitian.eigenvalues i * (coeff hp x j)^2 := by
        apply sum_le_sum
        intro j hj
        rw [coeff_apply, mul_left_comm, ← sq]
        exact mul_le_mul_of_nonneg_right (hi j hj) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, coeff_len, hx, mul_one]
  exact ⟨i, le_trans (show 49/100 ≤ 49/50*t*(x ⬝ᵥ (G⁻¹ *ᵥ x)) by
    linarith only [h₃]) ((hl x).trans h₄)⟩

private theorem split_spd_scalar {a x y z : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hy : y = a^m*z) (hx : a*x = y) :
    y*x ≤ (5/2)*y^2 + (5/2)*(2/5)^(2*m)*z^2 := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_left_comm a y, hx, ← sq]
  by_cases h : 2/5 ≤ a
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg y),
      (show (0:ℝ) ≤ a*(2/5)^(2*m)*z^2 by positivity)]
  · have hb : a^(2*m) ≤ (5/2)*a*(2/5)^(2*m) := by
      obtain ⟨t,ht⟩ : ∃ t, 2*m = t+1 := ⟨2*m-1, by omega⟩
      rw [ht, pow_succ, pow_succ]
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha.le (le_of_not_ge h) t) ha.le]
    have he : y^2 = a^(2*m)*z^2 := by
      rw [hy, mul_pow, ← pow_mul, Nat.mul_comm m 2]
    linarith only [he, mul_le_mul_of_nonneg_right hb (sq_nonneg z),
      mul_nonneg ha.le (sq_nonneg y)]

/-- Split the spectrum at 2/5. The second term pays for the entire
low-eigenvalue part without any lower bound on the eigenvalues of P. -/
theorem split_spd (hp : P.PosDef) (z : Vec n) (hm : 0 < m) :
    let y := P^m *ᵥ z
    y ⬝ᵥ (P⁻¹ *ᵥ y) ≤ (5/2)*len2 y + (5/2)*(2/5)^(2*m)*len2 z := by
  intro y
  have hy : P *ᵥ (P⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hp.isUnit), one_mulVec]
  rw [← coeff_dot hp, dotProduct, ← coeff_len hp y, ← coeff_len hp z, Finset.mul_sum,
    Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => split_spd_scalar (hp.eigenvalues_pos i) hm (coeff_pow hp z i m) ?_
  rw [← coeff_apply, hy]


theorem decay_spd (hL : 1 ≤ L) (hn : n ≤ 2^L) :
    12 * (n:ℝ) * (2/5)^(2*(10*L)) ≤ (49/100)^(2*(10*L)) := by
  have hdim : (n:ℝ) ≤ 2^L := by exact_mod_cast hn
  have hc : 12*(n:ℝ) ≤ (3/2)^(10*L) := by
    calc
      _ ≤ 16 * (2:ℝ)^L := mul_le_mul (by norm_num) hdim (by positivity) (by positivity)
      _ ≤ 16^L * (2:ℝ)^L := mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hL) (by positivity)
      _ = (32:ℝ)^L := by rw [← mul_pow]; norm_num
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_mul _ 2 (10*L), pow_mul _ 2 (10*L)]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem estimate_spd (hp : P.PosDef) {i : Fin n}
    (hi : 49/100 ≤ hp.isHermitian.eigenvalues i) (hL : 1 ≤ L) (hn : n ≤ 2^L)
    {z : Fin n → Bool} (hz : 1/2 ≤ (coeff hp (Stack.signs z) i)^2) :
    let y := run P (10*L) z
    y ≠ 0 ∧ y ⬝ᵥ (P⁻¹ *ᵥ y) ≤ 35/12 * len2 y := by
  intro y
  have hb : (49/100)^(2*(10*L))/2 ≤ len2 y := powered_overlap hp hi hz _
  have hu : y ⬝ᵥ (P⁻¹ *ᵥ y) ≤ (5/2)*len2 y + (5/2)*(2/5)^(2*(10*L))*len2 (Stack.signs z) :=
    split_spd hp (Stack.signs z) (by omega : 0 < 10*L)
  rw [sign_len] at hu
  constructor
  · have hpos : 0 < len2 y := lt_of_lt_of_le (by positivity) hb
    intro h
    simp [h,len2] at hpos
  · linarith only [hu,hb,decay_spd hL hn]

/-- A single direction, fixed before drawing any signs, suffices to make
the exact Rayleigh comparison pass on its overlap event. -/
theorem direction_spd (ha : A.PosDef) (hn : 0 < n) (hp₀ : 0 < t)
    (hsmall : sv A (n-1) ≤ t) (hq : Accurate (shifted A t) Q θ) (ht : θ ≤ 1/50)
    (hL : 1 ≤ L) (hdim : n ≤ 2^L) :
    ∃ w : Vec n, len2 w = 1 ∧ ∀ z, 1/2 ≤ (w ⬝ᵥ Stack.signs z)^2 →
      Check A t (run (t • Q) (10*L) z) := by
  have hg : (shifted A t).PosDef := shifted_pos ha hp₀
  obtain ⟨hp,hb⟩ := scaled_bounds hg hp₀ hq ht
  obtain ⟨i,hi⟩ := shifted_eigenvalue ha hn hp₀ hsmall hp (fun x => (hb x).1)
  refine ⟨(hp.isHermitian.eigenvectorBasis i).ofLp, eigen_unit hp i, fun z hz => ?_⟩
  rw [← coeff_eq hp] at hz
  obtain ⟨hy,he⟩ := estimate_spd hp hi hL hdim hz
  let y := run (t • Q) (10*L) z
  have hh := inv_transfer hg hp (by positivity : 0 < 51/50*t) (fun x => (hb x).2) y
  rw [shifted_form] at hh
  refine ⟨hy, ?_⟩
  change y ⬝ᵥ (A *ᵥ y) ≤ 2*t*len2 y
  linarith only [hh, mul_le_mul_of_nonneg_left he hp₀.le,
    mul_nonneg hp₀.le (len2_nonneg y)]

open scoped Classical

/-- One uniformly random sign vector passes with probability at least 1/12. -/
theorem probability_spd (ha : A.PosDef) (hn : 0 < n) (hp₀ : 0 < t)
    (hsmall : sv A (n-1) ≤ t) (hq : Accurate (shifted A t) Q θ) (ht : θ ≤ 1/50)
    (hL : 1 ≤ L) (hdim : n ≤ 2^L) :
    (1:ℝ)/12 ≤ ∑ z with Check A t (run (t • Q) (10*L) z), (Stack.fair n).mass z := by
  obtain ⟨w,hw,hpass⟩ := direction_spd ha hn hp₀ hsmall hq ht hL hdim
  refine (Stack.fair_overlap w hw).trans <|
    sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (Stack.fair n).nn z)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, hpass z (mem_filter.mp hz).2⟩

/-- All trials miss the certificate precisely when no powered sign vector
y passes the exact Rayleigh check. -/
def SpdAdvance (A P : Mat n) (t : ℝ) (L : ℕ) (z : Fin (1000*L) → Fin n → Bool) : Prop :=
  ∃ j, Check A t (run P (10*L) (z j))

theorem spd_advance_sound (ha : A.PosDef) (hn : Normalized A) {z : Fin (1000*L) → Fin n → Bool} (h : SpdAdvance A P t L z) :
    sv A (n-1)^2 ≤ 4*t^2 := by
  obtain ⟨_,hy⟩ := h
  exact check_sound ha hn hy

/-- When the least singular value is at most the trial scale,
the probability of failure to advance is at most 10⁻⁸ L⁻⁶. The supplied
inverse approximation is fixed before the independent draws. -/
theorem spd_trial_failure (ha : A.PosDef) (hn : 0 < n) (hs : 0 < t)
    (hsmall : sv A (n-1) ≤ t) (hL : 1 ≤ L) (hdim : n ≤ 2^L)
    (hq : Accurate (shifted A t) Q (1 / 2^(200*L))) :
    (∑ z with ¬ SpdAdvance A (t • Q) t L z, (Stack.draws (1000*L) n).mass z) ≤
      1 / (10^8 * (L:ℝ)^6) := by
  have ht : (1:ℝ)/2^(200*L) ≤ 1/50 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (50:ℝ) ≤ 2^6)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp := probability_spd ha hn hs hsmall hq ht hL hdim
  have h := repeated_failure (fun z => Check A t (run (t • Q) (10*L) z)) hp (1000*L)
  simpa only [SpdAdvance, not_exists] using h.trans (failure_decay hL)

/-! ## Shifted solve used in each power iteration -/

open KE01.Recursive
variable {q : Code n} {κ ε : ℝ}

/-- The implication is on the analysis predicate Reached. A right singular
vector witnesses the predicate without being computed by the algorithm. -/
theorem reached_of_check (ha : A.PosDef) (hn : Normalized A)
    (hj : Reached A j) {y : Vec n} (hy : Check A (Real.sqrt (scale n j)) y) :
    Reached A (j+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
  · exact hj i hl
  · obtain ⟨w,_⟩ := hn.2
    have hdim := Nat.zero_lt_of_lt w.isLt
    have he := check_sound ha hn hy
    rw [Real.sq_sqrt (scale_pos hdim i).le] at he
    obtain ⟨v,hv,hAv⟩ := min_direction A hdim
    refine ⟨v, ?_, ?_⟩
    · intro h
      simp [h,len2] at hv
    · simpa only [hv,hAv,mul_one] using he

def shiftApply (A : Mat n) (t : ℝ) (x : Vec n) : Work (Vec n) :=
  let u := mv A x
  ⟨u.val + t • x, u.ops + 2*n⟩

theorem shiftApply_spec (A : Mat n) (t : ℝ) (x : Vec n) :
    (shiftApply A t x).val = shifted A t *ᵥ x := by
  simp only [shiftApply,shifted,add_mulVec,smul_mulVec,one_mulVec,mv_val]

theorem shiftApply_cost (A : Mat n) (t : ℝ) (x : Vec n) :
    (shiftApply A t x).ops ≤ 2*nnz A + 2*n := by simp [shiftApply]

/-- Both the shifted and unshifted last stage use the same interval.
The bounds use only the input t, κ, and powers of two. -/
def testCode (A : Mat n) (q : Code n) (t κ : ℝ) (L : ℕ) : Code n :=
  let h := 4*κ*t
  let a := 1/(4*(h/t))
  let m := Refine.degree a 4 L
  ⟨op (shifted A t) (symmetrize A q.mat h) a 4 m,
    kernel (shiftApply A t) (symKernel A h q.eval) a 4 m,
    (m+1)*(2*q.cost + 6*nnz A + 24*n + 33)⟩

theorem test_valid (A : Mat n) (ht : 0 < t) (hκ : 1 ≤ κ) (hv : q.Valid) (L : ℕ) :
    (testCode A q t κ L).Valid := by
  have hh : t ≤ 4*κ*t := le_mul_of_one_le_left ht.le (by linarith)
  obtain ⟨h₁,h₂⟩ := final_endpoints ht hh
  constructor <;> intro x
  · exact kernel_spec h₁ h₂ (shiftApply_spec A t) (symKernel_spec A _ hv.1) x
  · let a := 1/(4*(4*κ*t/t))
    let m := Refine.degree a 4 L
    refine (kernel_cost (a := a) (b := 4) (m := m) (shiftApply_cost A t)
      (symKernel_cost A (4*κ*t) hv.2) x).trans ?_
    exact Nat.mul_le_mul_left _ (by omega)

theorem test_accurate (ha : A.PosDef) (hn : Normalized A)
    (hκ : 1 ≤ κ) (hL : 1 ≤ L) (hj : j ≤ L)
    (hq : Accurate (Switch.primal A (baseShift (scale n j) κ)) q.mat (theta L)) :
    let t := Real.sqrt (scale n j)
    Accurate (shifted A t) (testCode A q t κ L).mat (theta L) := by
  intro t
  have ht : 0 < t := root_pos hn j
  have hh : t ≤ 4*κ*t := le_mul_of_one_le_left ht.le (by linarith)
  have hpos : 0 ≤ scale n j := by unfold scale; positivity
  have heq : (4*κ*t)^2 = baseShift (scale n j) κ := by
    unfold t baseShift
    rw [mul_pow, Real.sq_sqrt hpos]
    ring
  rw [← heq] at hq
  obtain ⟨hz,hi⟩ := spd_bound ha hn hL hj hh hq
  have hu := smaller_shift ha ht hh hi
  obtain ⟨h₁,h₂⟩ := final_endpoints ht hh
  have hg := shifted_pos ha ht
  refine accurate hg hz h₁ h₂ ?_ hL (degree_bounds h₁ h₂ L).1
  intro x
  refine ⟨le_trans ?_ (hu x).1,(hu x).2⟩
  have hq' : 0 ≤ x ⬝ᵥ ((shifted A t)⁻¹ *ᵥ x) := by
    simpa using hg.inv.posSemidef.dotProduct_mulVec_nonneg x
  have hk : 0 < 4*κ*t/t := div_pos (ht.trans_le hh) ht
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) hq'

/-- Worst-case work of either last refinement. Both estimates hold
even if the samples produced an inaccurate preconditioner. -/
theorem last_costs (A : Mat n) (ht : 0 < t) (hκ : 1 ≤ κ) (hL : 1 ≤ L)
    (hv : q.Valid) (b : Vec n) :
    let c := (testCode A q t κ L).cost
    (solveKernel A q.eval (4*κ*t) t L b).ops ≤ c ∧
    (c:ℝ) ≤ 3202*(L:ℝ)*Real.sqrt κ * ((2*q.cost+6*nnz A+24*n+33 : ℕ):ℝ) := by
  intro c
  let a := 1/(4*(4*κ*t/t))
  let m := Refine.degree a 4 L
  have hh : t ≤ 4*κ*t := le_mul_of_one_le_left ht.le (by linarith)
  constructor
  · have hw (y : Vec n) : (mv A y).ops ≤ 2*nnz A := (mv_ops A y).le
    refine (kernel_cost (a := a) (b := 4) (m := m) hw
      (symKernel_cost A (4*κ*t) hv.2) b).trans ?_
    exact Nat.mul_le_mul_left _ (by omega)
  · unfold c testCode
    dsimp only
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have he := final_length ht hh hL
    rw [mul_div_cancel_right₀ _ ht.ne', Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num] at he
    rw [mul_div_cancel_right₀ _ ht.ne']
    linarith only [he]

/-! ## Costed trial after building the inverse chain

The arithmetic below starts with the precomputed endpoint parameters
and integer refinement degree. Fair signs are the random input. All
probes are performed, and the answer is computed even on paths where
the scale will be halved. This gives a pathwise bound. -/

def powerKernel (f : Code n) (t : ℝ) (z : Fin n → Bool) : ℕ → Work (Vec n)
  | 0 => ⟨Stack.signs z, 0⟩
  | m+1 =>
    let y := powerKernel f t z m
    let v := f.eval y.val
    ⟨t • v.val, y.ops + v.ops + n⟩

theorem powerKernel_spec {f : Code n} (hf : f.Valid) (t : ℝ) (z : Fin n → Bool) (m : ℕ) :
    let y := powerKernel f t z m
    y.val = run (t • f.mat) m z ∧ y.ops ≤ m*(f.cost+n) := by
  induction m with
  | zero => simp [powerKernel,run]
  | succ m ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have hv := hf.2 (powerKernel f t z m).val
    rw [powerKernel]
    constructor
    · dsimp only
      rw [hf.1,h₁]
      unfold run
      rw [pow_succ',← mulVec_mulVec,smul_mulVec]
    · dsimp only
      rw [Nat.succ_mul]
      omega

/-- Four scalar slots cover forming the threshold and both comparisons.
The squared length is shared between the two comparisons. -/
def probe (A : Mat n) (t : ℝ) (f : Code n) (L : ℕ) (z : Fin n → Bool) : Work Bool :=
  let y := powerKernel f t z (10*L)
  let v := mv A y.val
  let d := len2 y.val
  ⟨decide (0 < d ∧ y.val ⬝ᵥ v.val ≤ 2*t*d), y.ops + v.ops + 4*n + 4⟩

theorem probe_spec {f : Code n} (hf : f.Valid) (A : Mat n) (t : ℝ) (L : ℕ) (z : Fin n → Bool) :
    let p := probe A t f L z
    (p.val = true ↔ Check A t (run (t • f.mat) (10*L) z)) ∧
    p.ops ≤ 10*L*(f.cost+n) + 2*nnz A + 4*n + 4 := by
  obtain ⟨hv,hc⟩ := powerKernel_spec hf t z (10*L)
  have hl (y : Vec n) : 0 < len2 y ↔ y ≠ 0 := by
    constructor
    · intro h he
      simp [he,len2] at h
    · exact fun h => lt_of_le_of_ne (len2_nonneg _) fun e =>
        h (dotProduct_self_eq_zero.mp e.symm)
  simp only [probe,hv,mv_val,mv_ops,decide_eq_true_eq,hl,Check,iff_self,true_and]
  omega

/-- A flag for continuing and a candidate answer when the flag is false. -/
def trial (A : Mat n) (q : Code n) (t κ : ℝ) (L : ℕ) (b : Vec n) (z : Trials L n) :
    Work (Bool × Vec n) :=
  let f := testCode A q t κ L
  let p := fun i => probe A t f L (z i)
  let y := solveKernel A q.eval (4*κ*t) t L b
  ⟨(decide (∃ i, (p i).val = true), y.val), (∑ i, (p i).ops) + y.ops⟩

theorem trial_spec (A : Mat n) (ht : 0 < t) (hκ : 1 ≤ κ) (hL : 1 ≤ L)
    (hv : q.Valid) (b : Vec n) (z : Trials L n) :
    let f := testCode A q t κ L
    let r := trial A q t κ L b z
    (r.val.1 = true ↔ SpdAdvance A (t • f.mat) t L z) ∧
    r.val.2 = (solveKernel A q.eval (4*κ*t) t L b).val ∧
    r.ops ≤ 1000*L*(10*L*(f.cost+n) + 2*nnz A + 4*n + 4) + f.cost := by
  intro f r
  have hf : f.Valid := test_valid A ht hκ hv L
  have hp := probe_spec hf A t L
  refine ⟨?_,rfl,?_⟩
  · unfold r trial SpdAdvance
    dsimp only
    rw [decide_eq_true_eq]
    exact exists_congr (fun i => (hp (z i)).1)
  · refine Nat.add_le_add ?_ (last_costs A ht hκ hL hv b).1
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => (hp (z i)).2)

private theorem trial_count {d c o : ℕ} (hL : 1 ≤ L) (hκ : 1 ≤ κ)
    (hd : n ≤ d) (hh : 2*nnz A + 4*n + 4 ≤ d)
    (hc : (c:ℝ) ≤ 3202*(L:ℝ)*Real.sqrt κ * (d:ℝ))
    (ho : o ≤ 1000*L*(10*L*(c+n) + 2*nnz A + 4*n + 4) + c) :
    (o:ℝ) ≤ 10^8 * (L:ℝ)^3 * Real.sqrt κ * d := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hr := Real.one_le_sqrt.mpr hκ
  let x := (L:ℝ)*Real.sqrt κ*d
  have hc' : (c:ℝ) ≤ 3202*x := by unfold x; linarith only [hc]
  have hdx : (d:ℝ) ≤ x := le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_mul_of_one_le_of_one_le hl hr)
  have hn : (n:ℝ) ≤ x := (Nat.cast_le.mpr hd).trans hdx
  have h₁ : 2*(nnz A:ℝ) + 4*n + 4 ≤ x := by
    have h := (Nat.cast_le (α := ℝ) |>.mpr hh).trans hdx
    push_cast at h
    exact h
  have hp : 0 ≤ x := (Nat.cast_nonneg _).trans hdx
  have h₂ := le_mul_of_one_le_left hp hl
  have h₃ := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg L) hp) hl
  have h₄ : 10*(L:ℝ)*(c+n) + 2*nnz A + 4*n + 4 ≤ 32031*L*x := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (add_le_add hc' hn)
      (Nat.cast_nonneg (α := ℝ) L)]
  have h₅ : (o:ℝ) ≤ 1000*L*(10*(L:ℝ)*(c+n) + 2*nnz A + 4*n + 4) + c := by
    exact_mod_cast ho
  have h₆ : (o:ℝ) ≤ 10^8 * (L:ℝ)^2 * x := by
    linarith only [h₅,h₃,h₂,hp,hc',mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) L)]
  exact h₆.trans_eq (by unfold x; ring)

/-- The power test and final solve together have square-root dependence
on κ outside the cost of constructing and applying the inverse chain.
The application bound is per path, even when no accuracy holds. -/
theorem trial_cost (A : Mat n) (ht : 0 < t) (hκ : 1 ≤ κ) (hL : 1 ≤ L)
    (hv : q.Valid) (b : Vec n) (z : Trials L n) :
    ((trial A q t κ L b z).ops:ℝ) ≤ 10^8 * (L:ℝ)^3 * Real.sqrt κ *
      ((2*q.cost+6*nnz A+24*n+33 : ℕ):ℝ) :=
  trial_count hL hκ (by omega) (by omega) (last_costs A ht hκ hL hv b).2
    (trial_spec A ht hκ hL hv b z).2.2

/-- Every observed advance satisfies the original trial history predicate.
This requires no accuracy assumption on the inverse or sketches. -/
theorem trial_advance (ha : A.PosDef) (hn : Normalized A)
    (hj : Reached A j) (hκ : 1 ≤ κ) (hL : 1 ≤ L) (hv : q.Valid)
    (b : Vec n) (z : Trials L n)
    (h : (trial A q (Real.sqrt (scale n j)) κ L b z).val.1 = true) :
    Reached A (j+1) := by
  obtain ⟨_,hy⟩ := (trial_spec A (root_pos hn j) hκ hL hv b z).1.mp h
  exact reached_of_check ha hn hj hy

/-- For any fixed accurate bottom inverse, the bad stopping event
has mass at most 10⁻⁸ L⁻⁶ over the fresh power probes. -/
theorem trial_stop (ha : A.PosDef) (hn : Normalized A) (hκ : 1 ≤ κ)
    (he : 0 < ε) (he' : ε < 1/2)
    (hv : q.Valid)
    (hq : Accurate (Switch.primal A (baseShift (scale n j) κ)) q.mat (theta (budget n j ε)))
    (b : Vec n) :
    let L := budget n j ε
    let r := trial A q (Real.sqrt (scale n j)) κ L b
    (∑ z : Trials L n with (r z).val.1 = false ∧
       ε^2 * len2 b < len2 (A *ᵥ (r z).val.2 - b), (Stack.draws (1000*L) n).mass z) ≤
       1 / (10^8 * (L:ℝ)^6) := by
  intro L r
  obtain ⟨i,_⟩ := hn.2
  have hd := Nat.zero_lt_of_lt i.isLt
  obtain ⟨hl,hdim,-⟩ := budget_spec hd j he he'
  have ht := root_pos hn j
  have hj : j ≤ L := by unfold L budget; omega
  by_cases hs : scale n j ≤ sv A (n-1)^2
  · have h := (chain_solve ha hn he he' hκ hs hq hv.1 hv.2 b).1
    have hgood (z : Trials L n) : ¬ ε^2 * len2 b < len2 (A *ᵥ (r z).val.2 - b) :=
      not_lt.mpr h
    simp [hgood]
  · have hsmall : sv A (n-1) ≤ Real.sqrt (scale n j) :=
      Real.le_sqrt_of_sq_le (le_of_not_ge hs)
    have hf := test_accurate ha hn hκ hl hj hq
    refine le_trans ?_ (spd_trial_failure ha hd ht hsmall hl hdim hf)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (Stack.draws (1000*L) n).nn z)
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
    have htrue : (r z).val.1 = true := (trial_spec A ht hκ hl hv b z).1.mpr h
    exact Bool.false_ne_true ((mem_filter.mp hz).2.1.symm.trans htrue)

/-! ## Raising the initial shift while keeping the same endpoint -/

variable {p : Ladder n} {B R T k N C e : ℕ} {D : Mat n} {η ω : ℝ}

/-- A complete conditional trial for a fixed ladder of row and column
samples. Only ridge comparisons and size bounds are assumed on the
samples. The scalar κ here can already include the raised-shift factor. -/
theorem ladder_result (ha : A.PosDef) (hn : Normalized A) (hκ : 1 ≤ κ)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hj : Reached A j) (he : 0 < ε) (he' : ε < 1/2)
    (hp : p.Good A D B R T (baseShift (scale n j) κ)) (b : Vec n) :
    let L := budget n j ε
    let f := p.raw A B R T L (baseShift (scale n j) κ) 0
    let r := trial A f (Real.sqrt (scale n j)) κ L b
    (∀ z, (r z).val.1 = true → Reached A (j+1)) ∧
    (∑ z : Trials L n with (r z).val.1 = false ∧
       ε^2 * len2 b < len2 (A *ᵥ (r z).val.2 - b), (Stack.draws (1000*L) n).mass z) ≤
       1 / (10^8 * (L:ℝ)^6) ∧
    ∀ z, ((r z).ops:ℝ) ≤ 10^8 * (L:ℝ)^3 * Real.sqrt κ *
      ((2*f.cost+6*nnz A+24*n+33 : ℕ):ℝ) := by
  intro L f r
  obtain ⟨i,_⟩ := hn.2
  have hdim := Nat.zero_lt_of_lt i.isLt
  obtain ⟨hl,hd,-⟩ := budget_spec hdim j he he'
  have hw : j ≤ L := by unfold L budget; omega
  have hscale : Scale n L j (baseShift (scale n j) κ) :=
    ⟨hdim,hl,hw,hd,le_baseShift (scale_pos hdim j) hκ⟩
  have hq : Accurate (Switch.primal A (baseShift (scale n j) κ)) f.mat (theta L) := by
    have h := hp.raw_correct hB hR hscale 0 (Nat.zero_le _)
    rw [show Recursive.shift B R (baseShift (scale n j) κ) 0 = baseShift (scale n j) κ by
      simp [Recursive.shift, Schedule.rhoN_start B hR]] at h
    exact h
  have hv : f.Valid := p.raw_valid hB hR hscale.positive _ _ _
  exact ⟨trial_advance ha hn hj hκ hl hv b, trial_stop ha hn hκ he he' hv hq b,
    trial_cost A (root_pos hn j) hκ hl hv b⟩

private theorem hit (κ : ℝ) (e : ℕ) : ∃ i : ℕ, i = e ∨ κ^2 ≤ 4^i :=
  ⟨e,Or.inl rfl⟩

/-- e is the exponent of the original rounded ratio. Only e comparisons
against κ² can be needed, even on a branch with very large κ. -/
def cut (κ : ℝ) (e : ℕ) : ℕ := Nat.find (hit κ e)

def start (κ : ℝ) (e : ℕ) : ℕ := 4 ^ cut κ e

def remaining (κ : ℝ) (e : ℕ) : ℕ := 4 ^ (e - cut κ e)

def raised (κ : ℝ) (e : ℕ) : ℝ := κ * 2 ^ cut κ e

theorem cut_le (κ : ℝ) (e : ℕ) : cut κ e ≤ e := Nat.find_min' (hit κ e) (Or.inl rfl)

theorem split_ratio (κ : ℝ) (e : ℕ) : start κ e * remaining κ e = 4^e := by
  rw [start,remaining,← pow_add,Nat.add_sub_of_le (cut_le κ e)]

theorem start_pos (κ : ℝ) (e : ℕ) : 1 ≤ start κ e := Nat.one_le_pow _ _ (by decide)

theorem remaining_pos (κ : ℝ) (e : ℕ) : 1 ≤ remaining κ e :=
  Nat.one_le_pow _ _ (by decide)

theorem remaining_le (κ : ℝ) (e : ℕ) : remaining κ e ≤ 4^e :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem start_le (hκ : 1 ≤ κ) (e : ℕ) : (start κ e:ℝ) ≤ 4*κ^2 := by
  rw [start,Nat.cast_pow,Nat.cast_ofNat]
  cases h : cut κ e with
  | zero => rw [pow_zero]; nlinarith
  | succ i =>
    have hprev : ¬(i = e ∨ κ^2 ≤ 4^i) :=
      Nat.find_min (hit κ e) (show i < cut κ e by omega)
    rw [pow_succ]
    linarith only [lt_of_not_ge (fun he => hprev (Or.inr he))]

theorem start_ge (h : 1 < remaining κ e) : κ^2 ≤ (start κ e:ℝ) := by
  rw [start,Nat.cast_pow,Nat.cast_ofNat]
  rcases (show cut κ e = e ∨ κ^2 ≤ 4^cut κ e from Nat.find_spec (hit κ e)) with he|he
  · simp [remaining,he] at h
  · exact he

theorem raised_eq (κ : ℝ) (e : ℕ) : raised κ e = κ * Real.sqrt (start κ e) := by
  rw [start,Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ)^(cut κ e) = ((2:ℝ)^cut κ e)^2 by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  rfl

theorem raised_one (hκ : 1 ≤ κ) (e : ℕ) : 1 ≤ raised κ e :=
  one_le_mul_of_one_le_of_one_le hκ (one_le_pow₀ (by norm_num))

theorem raised_le (hκ : 1 ≤ κ) (e : ℕ) : Real.sqrt (raised κ e) ≤ 2*κ := by
  have hp : 0 < κ := by linarith
  have h : Real.sqrt (start κ e) ≤ 2*κ :=
    Real.sqrt_le_iff.mpr ⟨by positivity,(start_le hκ e).trans_eq (by ring)⟩
  rw [raised_eq, Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left h hp.le]⟩

/-- The shifted chain ends at exactly the same terminal regularization
as the general one. This identity also covers zero remaining levels. -/
theorem terminal_same (hB : 1 < B) (s κ : ℝ) (e : ℕ) :
    Recursive.shift B (remaining κ e) (baseShift s (raised κ e))
      (Schedule.depth B (remaining κ e)) = baseShift s κ * 4^e := by
  have hs : (start κ e:ℝ) * remaining κ e = 4^e := by exact_mod_cast split_ratio κ e
  rw [Recursive.shift,Schedule.rhoN_last hB,raised_eq,baseShift,baseShift,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← hs]
  ring

/-- Dense application cost in the terminal-only branch. Taking eighth
powers gives 16 N κ⁴ k¹⁵ on the right. The weighted exponents there
are exactly 1/8 and 7/8. -/
theorem terminal_dense {r N k : ℝ} (hN : 0 ≤ N) (hk : 0 < k) (hκ : 0 ≤ κ)
    (hr : 0 ≤ r) (hu : r ≤ 4*Real.sqrt (N/k)) :
    Real.sqrt (κ * Real.sqrt r) * k^2 ≤
      2 * (N*κ + κ^((3:ℝ)/7) * k^((15:ℝ)/7)) := by
  let a : ℝ := κ^((3:ℝ)/7) * k^((15:ℝ)/7)
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a^7 = κ^3*k^15 := by
    unfold a
    rw [mul_pow,← Real.rpow_mul_natCast hκ,← Real.rpow_mul_natCast hk.le,
      show ((3:ℝ)/7)*(↑(7:ℕ):ℝ) = ↑(3:ℕ) by norm_num,
      show ((15:ℝ)/7)*(↑(7:ℕ):ℝ) = ↑(15:ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
  have h₁ : r^2*k ≤ 16*N := by
    have h := pow_le_pow_left₀ hr hu 2
    rw [mul_pow, Real.sq_sqrt (by positivity), show (4:ℝ)^2 = 16 by norm_num,
      ← mul_div_assoc, le_div_iff₀ hk] at h
    exact h
  have h₂ : (Real.sqrt (κ * Real.sqrt r) * k^2)^8 = κ^4*k^15*(r^2*k) := by
    rw [mul_pow,show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt (by positivity),mul_pow,
      show (4:ℕ) = 2*2 by decide,pow_mul (Real.sqrt r),Real.sq_sqrt hr]
    ring
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [h₂]
  calc
    _ ≤ κ^4*k^15*(16*N) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 16 * (N*κ * a^7) := by rw [he]; ring
    _ ≤ (2:ℝ)^8 * ((N*κ + a) * (N*κ + a)^7) :=
      mul_le_mul (by norm_num) (mul_le_mul (le_add_of_nonneg_right ha)
        (pow_le_pow_left₀ ha (le_add_of_nonneg_left (by positivity)) 7) (by positivity)
        (by positivity)) (by positivity) (by positivity)
    _ = (2 * (N*κ+a))^8 := by rw [mul_pow, pow_succ' (N*κ+a) 7]

/-- In the nonterminal branch, raising by r ≥ κ² pays for every
outer invocation of the dense part. -/
theorem dense_cancel (hκ : 1 ≤ κ) (h : 1 < remaining κ e) :
    Real.sqrt (raised κ e) * Real.sqrt (remaining κ e) ≤ Real.sqrt ((4:ℝ)^e) := by
  have hc : κ ≤ Real.sqrt (start κ e) := Real.le_sqrt_of_sq_le (start_ge h)
  have hd : raised κ e ≤ (start κ e:ℝ) := by
    rw [raised_eq]
    exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans_eq
      (by rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)])
  have hp := raised_one hκ e
  rw [← Real.sqrt_mul (by linarith : 0 ≤ raised κ e)]
  apply Real.sqrt_le_sqrt
  exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (remaining κ e))).trans_eq
    (by exact_mod_cast split_ratio κ e)

def charge (N k : ℕ) (κ η : ℝ) : ℝ :=
  (N:ℝ)*κ + (k:ℝ)^((7:ℝ)/3+η) + κ^((3:ℝ)/7) * (k:ℝ)^((15:ℝ)/7)

theorem charge_le (N k : ℕ) (hκ : 1 ≤ κ) (η : ℝ) : (N:ℝ)*κ ≤ charge N k κ η := by
  have hp : 0 < κ := by linarith
  unfold charge
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem charge_nn (N k : ℕ) (hκ : 1 ≤ κ) (η : ℝ) : 0 ≤ charge N k κ η :=
  (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ κ)).trans (charge_le N k hκ η)

open KE01.Schedule

private theorem dense_level (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N)
    (hκ : 1 ≤ κ) (hη : 0 < η) (hB : 1 < B)
    (he : e = roundExp n N k) (hR : R = remaining κ e) (hT : T = depth B R) :
    Real.sqrt (raised κ e) * (Real.sqrt R * (B:ℝ)^(5*(T:ℝ)+7) * (k:ℝ)^2) ≤
      (4:ℝ)^((1:ℝ)/2+ChainCost.delta η) * (B:ℝ)^((12:ℝ)+25/(4*ChainCost.delta η)) *
        (2 * charge N k κ η) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hκ' : 0 < κ := by linarith
  have hB' : 1 ≤ (B:ℝ) := by exact_mod_cast hB.le
  have hd := ChainCost.delta_pos hη
  have hm : (4:ℝ)^e ≤ 4 * min ((n:ℝ)/k) (Real.sqrt ((N:ℝ)/k)) := by
    rw [he,← Nat.cast_ofNat (R := ℝ) (n := 4),← Nat.cast_pow]
    exact (rounded_spec hk hkn hn).2.le
  have hR1 : 1 ≤ R := hR.symm ▸ remaining_pos κ e
  have hc := charge_nn N k hκ η
  rcases hR1.eq_or_lt with hs | hs
  · have ht : T = 0 := Nat.eq_zero_of_le_zero
      (by rw [hT]; exact depth_le_of_le hB (by simp [← hs]))
    have hstart : (start κ e:ℝ) = 4^e := by
      have h := split_ratio κ e
      rw [← hR,← hs,mul_one] at h
      exact_mod_cast h
    have hu := terminal_dense (Nat.cast_nonneg N) hk' hκ'.le (Nat.cast_nonneg _)
      (hstart.le.trans (hm.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))))
    have hpart : Real.sqrt (raised κ e) * (k:ℝ)^2 ≤ 2 * charge N k κ η := by
      rw [raised_eq]
      unfold charge
      linarith only [hu, Real.rpow_nonneg hk'.le ((7:ℝ)/3+η)]
    have he₁ : 1 ≤ (4:ℝ)^((1:ℝ)/2+ChainCost.delta η) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have he₂ : (B:ℝ)^(5*(T:ℝ)+7) ≤ (B:ℝ)^((12:ℝ)+25/(4*ChainCost.delta η)) := by
      refine Real.rpow_le_rpow_of_exponent_le hB' ?_
      rw [ht,Nat.cast_zero]
      linarith only [show (0:ℝ) ≤ 25/(4*ChainCost.delta η) by positivity]
    rw [← hs,Nat.cast_one,Real.sqrt_one,one_mul,mul_left_comm]
    exact mul_le_mul (he₂.trans (le_mul_of_one_le_left (by positivity) he₁))
      hpart (by positivity) (by positivity)
  · have hdepth : (B:ℝ)^(((T:ℝ)-1)^2) ≤ (4:ℝ)^e := by
      rw [hT]
      refine (depth_rpow hB hs).trans ?_
      rw [hR]
      exact_mod_cast remaining_le κ e
    have hr : (1:ℝ) ≤ (k:ℝ)^(7/3 + η - 7/3 - η) := by
      rw [show (7:ℝ)/3+η-7/3-η = 0 by ring,Real.rpow_zero]
    have hw := ChainCost.rounded_endpoint (Nat.cast_nonneg n) (Nat.cast_nonneg N)
      hk' zero_le_one hη hr hB' hdepth hm
    rw [one_mul,mul_one] at hw
    have h₀ : Real.sqrt (raised κ e) * Real.sqrt R ≤ Real.sqrt ((4:ℝ)^e) :=
      hR.symm ▸ dense_cancel hκ (hR ▸ hs)
    rw [← mul_assoc,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (by positivity))
      (sq_nonneg _)).trans (hw.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold charge at hc ⊢
    linarith only [hc,le_mul_of_one_le_right (Nat.cast_nonneg N) hκ, show (0:ℝ) ≤ κ^((3:ℝ)/7) * (k:ℝ)^((15:ℝ)/7) by positivity]

/-- Cost bound for each suffix with the raised starting shift. This
includes the square-root multiplier of the two outer polynomial calls.
The hypotheses on sizes are the same cap tests as in the main chain,
with its ratio reduced to the remaining power of four. -/
theorem suffix_bound {w f : ℕ → ℕ} {i : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N) (hκ : 1 ≤ κ) (hη : 0 < η)
    (hC : 2 ≤ C) (hL : 1 ≤ L) (hdim : n ≤ 2^L)
    (he : e = roundExp n N k) (hB : B = base C L)
    (hR : R = remaining κ e) (hT : T = depth B R)
    (hc : Caps B R T L N k w) (hf : Edges B R T w f) (hi : i ≤ T) :
    Real.sqrt (raised κ e) * ((f i:ℝ) + w i) ≤
      coefficient C (ChainCost.delta η) * (L:ℝ)^(logPower (ChainCost.delta η)) *
      (2 * charge N k κ η) := by
  have hB4 : 4 ≤ B := hB.symm ▸ (base_spec hC hL).1
  have hb : 1 < B := by omega
  have hr : 1 ≤ R := hR.symm ▸ remaining_pos κ e
  have htl : T ≤ L := by
    rw [hT]
    refine depth_le hB4 ?_
    rw [hR]
    exact (remaining_le κ e).trans (by rw [he]; exact rounded_le hk hdim)
  have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast hb.le
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hlast : held f w i T ≤ (allowance B L:ℝ) * (k:ℝ)^2 := by
    rw [held,max_eq_left hi]
    exact_mod_cast hf.end_cost hc.terminal hL hk
  have hedges := hf.held_step hb.le hr i
  have hc' : ∀ l < T, (w l:ℝ) ≤ allowance B L *
      ((B:ℝ)^(4*(l:ℝ)+6) * ((N:ℝ) / (B:ℝ)^((l:ℝ)^2) + (k:ℝ)^2)) := by
    rw [hT] at hc ⊢
    exact hc.interior_real hb hr
  have hu := ChainCost.unroll hb' hr' (Nat.cast_nonneg N) (Nat.cast_nonneg (allowance B L))
    hedges hc' hlast
  rw [held,max_eq_right (Nat.zero_le i)] at hu
  have hden := dense_level hk hkn hn hκ hη hb he hR hT
  have hs : Real.sqrt (raised κ e) * ((B:ℝ)^26 * N) ≤
      (B:ℝ)^26 * (2 * charge N k κ η) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [charge_le N k hκ η,
      mul_le_mul_of_nonneg_right (raised_le hκ e) (Nat.cast_nonneg N)]
  have hpos := charge_nn N k hκ η
  refine (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (overhead hC hL htl hB _) (by positivity)))
  rw [mul_left_comm (Real.sqrt _),mul_assoc ((T+1:ℝ)*allowance B L),mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact add_le_add hs hden

/-! ## Observable residual check and total application bound -/

/-- The first flag requests a smaller scale. With no such request,
the second flag accepts the candidate using a direct residual test.
The checking computation itself uses no spectral data. -/
def checked (A : Mat n) (q : Code n) (t κ ε : ℝ) (L : ℕ) (b : Vec n) (z : Trials L n) :
    Work (Bool × Bool × Vec n) :=
  let r := trial A q t κ L b z
  let v := mv A r.val.2
  ⟨(r.val.1,decide (len2 (v.val - b) ≤ ε^2 * len2 b),r.val.2),
   r.ops + v.ops + 5*n + 3⟩

theorem checked_spec (A : Mat n) (q : Code n) (t κ ε : ℝ) (L : ℕ) (b : Vec n) (z : Trials L n) :
    let y := (checked A q t κ ε L b z).val
    y.2.1 = true ↔ len2 (A *ᵥ y.2.2 - b) ≤ ε^2 * len2 b := by
  simp only [checked,mv_val,decide_eq_true_eq]

/-- Count interior probe applications, power testing, the final solve and
its residual test. This definition excludes construction of the terminal
inverse, sampling, and other non-application setup. -/
def applications (A : Mat n) (p : Ladder n) (B R T L : ℕ) (s κ ε : ℝ) (b : Vec n) (z : Trials L n) :=
  let u := baseShift s κ
  (∑ i ∈ range T, sketchSlots A p B R T L u i) +
    (checked A (p.raw A B R T L u 0) (Real.sqrt s) κ ε L b z).ops

private theorem checked_charge {H : ℝ} (b : Vec n) (z : Trials L n)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) (hL : 1 ≤ L) (hκ : 1 ≤ κ)
    (ht : 0 < t) (hv : q.Valid) (hB : 1 ≤ B) (ε : ℝ)
    (h₁ : (nnz A:ℝ) * Real.sqrt κ ≤ H)
    (h₂ : Real.sqrt κ * q.cost ≤ 7 * B * H) :
    ((checked A q t κ ε L b z).ops:ℝ) ≤ 10^11 * (L:ℝ)^3 * (B:ℝ)^2 * H := by
  have hw := trial_cost A ht hκ hL hv b z
  push_cast at hw
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hr := Real.one_le_sqrt.mpr hκ
  have h₃ : (nnz A:ℝ) ≤ H := (le_mul_of_one_le_right (by positivity) hr).trans h₁
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans h₃
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) ≤ nnz A := by exact_mod_cast hN
  have h₄ : H ≤ (B:ℝ)^2*H := le_mul_of_one_le_left hH (one_le_pow₀ hb)
  have h₅ : (B:ℝ)*H ≤ (B:ℝ)^2*H := mul_le_mul_of_nonneg_right (by nlinarith) hH
  have h₆ : (B:ℝ)^2*H ≤ (L:ℝ)^3*(B:ℝ)^2*H := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)
  have h₇ : Real.sqrt κ * (2*q.cost + 6*nnz A + 24*n + 33) ≤ 77 * (B:ℝ)^2*H := by
    have h₀ := Real.sqrt_nonneg κ
    linarith only [h₁,h₂,h₄,h₅,mul_le_mul_of_nonneg_right hN' h₀,
      mul_le_mul_of_nonneg_right hn' h₀]
  have hl' := mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ (L:ℝ)^3)
  simp only [checked,mv_ops,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hw,hl',h₃,hN',hn',h₄,h₆,hH]

theorem applications_charge {H s : ℝ} (b : Vec n) (z : Trials L n) (hp : SparseRows A p T)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hs : 0 < s) (hκ : 1 ≤ κ) (hT : T ≤ L)
    (h₁ : (nnz A:ℝ) * Real.sqrt κ ≤ H)
    (h₂ : ∀ i ≤ T, Real.sqrt κ * ((p.time B R T L (baseShift s κ) i:ℝ) + p.width T i) ≤ H)
    (ε : ℝ) :
    (applications A p B R T L s κ ε b z:ℝ) ≤ 10^12 * (L:ℝ)^3 * (B:ℝ)^2 * H := by
  let a := baseShift s κ
  have hu : 0 < a := hs.trans_le (le_baseShift hs hκ)
  have hr := Real.one_le_sqrt.mpr hκ
  have h₃ : (nnz A:ℝ) ≤ H := (le_mul_of_one_le_right (by positivity) hr).trans h₁
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans h₃
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hraw (i) (hi : i ≤ T) :
      Real.sqrt κ * (p.raw A B R T L a i).cost ≤ 7 * B * H :=
    raw_charge hp hi hn hN hL hb hB hR hu hr h₁ (h₂ i hi)
  have hsketch (i) (hi : i ∈ range T) :
      (sketchSlots A p B R T L a i:ℝ) ≤ 10^7 * L * (B:ℝ)^2 * H :=
    sketch_charge hp (mem_range.mp hi) hn hN hL hb hB hH h₃
      ((le_mul_of_one_le_left (by positivity) hr).trans (hraw _ (mem_range.mp hi)))
  have hsum := sum_le_sum hsketch
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hupp : (T:ℝ) ≤ (L:ℝ)^2 := (Nat.cast_le.mpr hT).trans (by nlinarith)
  have hi := hsum.trans (mul_le_mul_of_nonneg_right hupp (by positivity))
  have ho := checked_charge b z hn hN hL hκ (Real.sqrt_pos.mpr hs)
    (p.raw_valid hB hR hu T L 0) hB ε h₁ (hraw 0 (Nat.zero_le _))
  unfold applications
  dsimp only
  rw [Nat.cast_add, Nat.cast_sum]
  have h₀ : 0 ≤ (L:ℝ)^3 * (B:ℝ)^2 * H := by positivity
  unfold a at hi ho
  linarith only [hi,ho,h₀]

/-- The explicit coefficient and exponent depend only on fixed schedule
parameters and the chosen positive slack η. -/
def factor (C : ℕ) (η : ℝ) :=
  32*10^12 * (C:ℝ)^4 * (1 + coefficient C (ChainCost.delta η))

def exponent (η : ℝ) := 7 + logPower (ChainCost.delta η)

theorem factor_nn (C : ℕ) (η : ℝ) : 0 ≤ factor C η := by
  have hp := coefficient_nonneg C (ChainCost.delta η)
  unfold factor
  positivity

/-- This arithmetic bound is pathwise under the integer caps and sparse
row supports. It does not assume the success of any spectral estimates. -/
theorem applications_bound (hk : 1 ≤ k) (hkn : k < n) (hN : n ≤ nnz A)
    (hκ : 1 ≤ κ) (hη : 0 < η) (hC : 2000000 ≤ C) (hL : 1 ≤ L) (hdim : n ≤ 2^L)
    (he : e = roundExp n (nnz A) k) (hB : B = base C L)
    (hR : R = remaining κ e) (hT : T = depth B R)
    (hc : Caps B R T L (nnz A) k (p.width T)) (hp : SparseRows A p T)
    {s : ℝ} (hs : 0 < s) (ε : ℝ) (b : Vec n) (z : Trials L n) :
    (applications A p B R T L s (raised κ e) ε b z:ℝ) ≤
      factor C η * (L:ℝ)^(exponent η) * charge (nnz A) k κ η := by
  have hC' : 2 ≤ C := by omega
  obtain ⟨hb₁,hb₂,hb₃⟩ := base_spec hC' hL
  rw [← hB] at hb₁ hb₂ hb₃
  have hb : 1 < B := by omega
  have hb' : (2000000*L)^2 ≤ B := (Nat.pow_le_pow_left (Nat.mul_le_mul_right L hC) 2).trans hb₂
  have hr : 1 ≤ R := hR.symm ▸ remaining_pos κ e
  have htl : T ≤ L := by
    rw [hT]
    refine depth_le hb₁ ?_
    rw [hR]
    exact (remaining_le κ e).trans (by rw [he]; exact rounded_le hk hdim)
  have hv := raised_one hκ e
  have hu : 0 < baseShift s (raised κ e) := hs.trans_le (le_baseShift hs hv)
  have hedge := p.edges hb hr hu hL hb' T
  let d := ChainCost.delta η
  let H := (1 + coefficient C d) * (L:ℝ)^(logPower d) * (2 * charge (nnz A) k κ η)
  have hpos := charge_nn (nnz A) k hκ η
  have hco := coefficient_nonneg C d
  have hH : 0 ≤ H := by unfold H; positivity
  have h₁ : (nnz A:ℝ) * Real.sqrt (raised κ e) ≤ H := by
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
    refine le_trans ?_ (show 2 * charge (nnz A) k κ η ≤ H from
      le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hL')))
    linarith only [charge_le (nnz A) k hκ η,
      mul_le_mul_of_nonneg_left (raised_le hκ e) (Nat.cast_nonneg (nnz A))]
  have h₂ (i) (hi : i ≤ T) : Real.sqrt (raised κ e) *
      ((p.time B R T L (baseShift s (raised κ e)) i:ℝ) + p.width T i) ≤ H := by
    refine (suffix_bound hk hkn hN hκ hη hC' hL hdim he hB hR hT hc hedge hi).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      (by positivity)
  have h₃ : (B:ℝ) ≤ 4*((C:ℝ)*L)^2 := by exact_mod_cast hb₃.le
  refine (applications_charge b z hp (by omega) hN hL hb' hb.le hr hs hv htl h₁ h₂ ε).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 2) (by positivity)) hH).trans_eq ?_
  unfold H d factor exponent
  rw [pow_add]
  ring

/-- The ordinary tail parameter is used in the charged bound. The
algorithm starts instead at the raised shift. Every advanced path has
the original witness predicate, allowing the usual logarithmic trial
limit. The probability estimate is conditional on fixed good samples. -/
theorem raised_trial
    (ha : A.PosDef) (hn : Normalized A) (hk : 1 ≤ k) (hkn : k < n)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1)) (hη : 0 < η)
    (he : 0 < ε) (he' : ε < 1/2) (hj : Reached A j) (hC : 2000000 ≤ C)
    (hL : L = budget n j ε) (hcut : e = roundExp n (nnz A) k) (hB : B = base C L)
    (hR : R = remaining κ e) (hT : T = depth B R)
    (hc : Caps B R T L (nnz A) k (p.width T)) (hp : SparseRows A p T)
    (hg : p.Good A D B R T (baseShift (scale n j) (raised κ e))) (b : Vec n) :
    let s := scale n j
    let f := p.raw A B R T L (baseShift s (raised κ e)) 0
    let r := checked A f (Real.sqrt s) (raised κ e) ε L b
    (∀ z, (r z).val.1 = true → Reached A (j+1)) ∧
    (∀ z, (r z).val.2.1 = true → len2 (A *ᵥ (r z).val.2.2 - b) ≤ ε^2*len2 b) ∧
    (∑ z : Trials L n with (r z).val.1 = false ∧ (r z).val.2.1 = false,
       (Stack.draws (1000*L) n).mass z) ≤ 1 / (10^8 * (L:ℝ)^6) ∧
    ∀ z, (applications A p B R T L s (raised κ e) ε b z:ℝ) ≤
      factor C η * (13 * logScale A ε)^(exponent η) * charge (nnz A) k κ η := by
  subst L
  intro s f r
  have hdim : 0 < n := by omega
  have hdet := (isUnit_iff_isUnit_det _).mp ha.isUnit
  have hN := Cubic.dim_le_nnz hdet
  obtain ⟨hl,hd,-⟩ := budget_spec hdim j he he'
  have hb : 1 ≤ B := by rw [hB]; exact (by decide : 1 ≤ 4).trans (base_spec (by omega) hl).1
  have hr : 1 ≤ R := hR.symm ▸ remaining_pos κ e
  obtain ⟨h₁,h₂,-⟩ := ladder_result ha hn (raised_one hκ e) hb hr hj he he' hg b
  have hv (z) := checked_spec A f (Real.sqrt s) (raised κ e) ε (budget n j ε) b z
  refine ⟨h₁,fun z => (hv z).mp,?_,?_⟩
  · refine le_trans ?_ h₂
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (Stack.draws _ n).nn z)
    intro z hz
    obtain ⟨h₃,h₄⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,h₃,lt_of_not_ge fun hh =>
      Bool.false_ne_true (h₄.symm.trans ((hv z).mpr hh))⟩
  · intro z
    have hlog := budget_log hkn hdet hn htail hj he he'
    refine (applications_bound hk hkn hN hκ hη hC hl hd hcut hB hR hT hc hp
      (scale_pos hdim j) ε b z).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog _) (factor_nn _ _)) (charge_nn _ _ hκ _)

/-! ## Endpoint and target-regime consequences -/

/-- The full original terminal mask and ridge mass estimates apply at
the last shift, even when the new schedule has depth zero. -/
theorem terminal_bounds (hk : 1 ≤ k) (hkn : k < n) (ha : A.PosDef)
    (hn : Normalized A) (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1))
    (hj : Reached A j) (hB : 1 < B) (he : e = roundExp n (nnz A) k) :
    let R := remaining κ e
    let u := Recursive.shift B R (baseShift (scale n j) (raised κ e)) (depth B R)
    let M := endpoint A (4^e) k
    (∀ x, Stack.ridge A u x ≤ 5 * Stack.ridge M u x ∧
      Stack.ridge M u x ≤ 5 * Stack.ridge A u x) ∧
    (∑ i, Stack.score M u i) ≤ 5*k := by
  intro R u M
  have hdet := (isUnit_iff_isUnit_det _).mp ha.isUnit
  refine terminal_estimates hk hkn hdet hn hκ htail hj hB
    (show 4^e = rounded n (nnz A) k by rw [he]; rfl) ?_
  unfold Schedule.shift u R
  rw [terminal_same hB, rhoN_last hB,Nat.cast_pow,Nat.cast_ofNat]
  exact le_rfl

/-- Computation of the raised probe root by field operations only. -/
theorem root_field (hκ : 1 ≤ κ) (e n j : ℕ) :
    Real.sqrt (baseShift (scale n j) (raised κ e)) =
      4*κ*(2:ℝ)^cut κ e * ((n:ℝ) / 2^j) := by
  have hpos : 0 ≤ scale n j := by unfold scale; positivity
  have hp : 0 < κ := by linarith
  have heq : baseShift (scale n j) (raised κ e) =
      (4*κ*(2:ℝ)^cut κ e * Real.sqrt (scale n j))^2 := by
    rw [mul_pow,Real.sq_sqrt hpos]
    unfold baseShift raised
    ring
  rw [heq,Real.sqrt_sq (by positivity),sqrt_scale]

theorem remaining_root {i : ℕ} (hB : B = base C L) (hR : R = remaining κ e) :
    ∃ a : ℕ, rhoN B R i = 4^a := by
  rw [hB,hR]
  unfold rhoN base remaining
  rw [← pow_mul]
  rcases le_total (4 ^ (Nat.clog 4 ((C*L)^2) * i^2)) (4 ^ (e - cut κ e)) with h|h
  · exact ⟨_, min_eq_left h⟩
  · exact ⟨_, min_eq_right h⟩

/-- Absorbing both extra powers in the KE-01 target. -/
theorem charge_target (N : ℕ) (hk : 1 ≤ k) (hκ : 1 ≤ κ)
    (hw : 7/3 + η ≤ ω) (hreg : κ ≤ (k:ℝ)^((7*ω-15)/3)) :
    charge N k κ η ≤ 2 * ((N:ℝ)*κ + (k:ℝ)^ω) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  have hκ' : 0 < κ := by linarith
  have h₁ := Real.rpow_le_rpow_of_exponent_le hk' hw
  have h₂ : κ^((3:ℝ)/7) * (k:ℝ)^((15:ℝ)/7) ≤ (k:ℝ)^ω := by
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hκ'.le hreg (by norm_num : (0:ℝ) ≤ 3/7)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul hkp.le,← Real.rpow_add hkp]
    congr 1
    ring
  unfold charge
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg N) hκ'.le]

/-- For ω ≥ 18/7 the SPD chain requires no extra restriction in the
branch κ ≤ k. The complementary branch uses the baseline solver. -/
theorem charge_all (N : ℕ) (hk : 1 ≤ k) (hκ : 1 ≤ κ)
    (hsmall : κ ≤ k) (hw : 18/7 ≤ ω) :
    charge N k κ (1/10) ≤ 2 * ((N:ℝ)*κ + (k:ℝ)^ω) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : (1:ℝ) ≤ (7*ω-15)/3 := by linarith
  apply charge_target N hk hκ (by linarith)
  simpa only [Real.rpow_one] using
    hsmall.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk' hb)

/-- A conditional trial statement for the original, unnormalized input.
The setup is still supplied as a ladder of samples. No hypotheses about
the accuracy of its inverse are required, only the sample properties
stated in Ladder.Good, the width caps and sparse row supports. -/
theorem input_target
    (ha : A.PosDef) (hk : 1 ≤ k) (hkn : k < n)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1))
    (hη : 0 < η) (hw : 7/3 + η ≤ ω) (hreg : κ ≤ (k:ℝ)^((7*ω-15)/3))
    (he : 0 < ε) (he' : ε < 1/2) (hC : 2000000 ≤ C) (b : Vec n) :
    ∃ a d, let c := |A a d|⁻¹
           let X := c • A
           let e := roundExp n (nnz A) k
           let R := remaining κ e
           0 < c ∧ Normalized X ∧ nnz X = nnz A ∧
           ∀ j, Reached X j →
             let L := budget n j ε
             let B := base C L
             let T := depth B R
             let s := scale n j
             let u := baseShift s (raised κ e)
             ∀ p : Ladder n, Caps B R T L (nnz A) k (p.width T) → SparseRows X p T →
               (∃ D, p.Good X D B R T u) →
               let f := p.raw X B R T L u 0
               let r := checked X f (Real.sqrt s) (raised κ e) ε L (c • b)
               (∀ z, (r z).val.1 = true → Reached X (j+1)) ∧
               (∀ z, (r z).val.2.1 = true → len2 (A *ᵥ (r z).val.2.2 - b) ≤ ε^2*len2 b) ∧
               (∑ z : Trials L n with (r z).val.1 = false ∧ (r z).val.2.1 = false,
                  (Stack.draws (1000*L) n).mass z) ≤ 1 / (10^8 * (L:ℝ)^6) ∧
               ∀ z, (applications X p B R T L s (raised κ e) ε (c • b) z:ℝ) ≤
                 factor C η * (13 * logScale A ε)^(exponent η) *
                   (2*((nnz A:ℝ)*κ + (k:ℝ)^ω)) := by
  have hdet := (isUnit_iff_isUnit_det _).mp ha.isUnit
  obtain ⟨a,d,hc,hn,hd,hsize,hsv,hcond⟩ := normalize hkn hdet htail
  refine ⟨a,d,hc,hn,hsize,?_⟩
  intro j hj L B T s u p hcap hp hg f r
  obtain ⟨D,hgood⟩ := hg
  have hc' : Caps B (remaining κ (roundExp n (nnz A) k)) T L (nnz (|A a d|⁻¹ • A)) k
      (p.width T) := hsize.symm ▸ hcap
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    raised_trial (ha.smul hc) hn hk hkn hκ hsv hη he he' hj hC
      rfl (show roundExp n (nnz A) k = roundExp n (nnz (|A a d|⁻¹ • A)) k by rw [hsize])
      rfl rfl rfl hc' hp hgood (|A a d|⁻¹ • b)
  refine ⟨h₁,fun z hz => (scaled_residual A b _ hc ε).mp (h₂ z hz),h₃,?_⟩
  intro z
  have hval := h₄ z
  have hl := budget_log hkn hd hn hsv hj he he'
  have hlog : logScale (|A a d|⁻¹ • A) ε = logScale A ε := by
    unfold logScale
    rw [hcond]
  rw [hlog] at hl hval
  have hpos : 0 ≤ 13 * logScale A ε := (Nat.cast_nonneg _).trans hl
  refine hval.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (factor_nn _ _) (pow_nonneg hpos _)))
  rw [hsize]
  exact charge_target _ hk hκ hw hreg

/-- The first failure to advance is pathwise finite. An upper bound on
the condition number is not required for the stopping rule. -/
theorem stop_exists {advance : ℕ → Bool} (ha : A.PosDef) (hn : Normalized A)
    (hkn : k < n) (htail : sv A k ≤ κ * sv A (n-1))
    (he : 0 < ε) (he' : ε < 1/2)
    (hstep : ∀ j, Reached A j → advance j = true → Reached A (j+1)) :
    ∃ j : ℕ, (j:ℝ)+1 ≤ 13 * logScale A ε ∧ Reached A j ∧ advance j = false ∧
      ∀ i < j, advance i = true := by
  have hdet := (isUnit_iff_isUnit_det _).mp ha.isUnit
  have hprev (j : ℕ) (h : ∀ i < j, advance i = true) : Reached A j := by
    induction j with
    | zero => exact reached_zero _
    | succ j ih => exact hstep j (ih (fun i hi => h i (by omega))) (h j (by omega))
  have hbound (j : ℕ) (hj : Reached A j) : (j:ℝ)+1 ≤ 13 * logScale A ε := by
    refine le_trans ?_ (budget_log hkn hdet hn htail hj he he')
    exact_mod_cast (show j+1 ≤ budget n j ε by unfold budget; omega)
  have hstop : ∃ j, advance j = false := by
    by_contra! h
    obtain ⟨j,hj⟩ := exists_nat_gt (13 * logScale A ε)
    have h := hbound j (hprev j fun i _ => by simpa using h i)
    linarith
  let j := Nat.find hstop
  have hh : ∀ i < j, advance i = true :=
    fun i hi => by simpa using Nat.find_min hstop hi
  exact ⟨j,hbound j (hprev j hh),hprev j hh,Nat.find_spec hstop,hh⟩

/-! ## All power probes, conditional on a fixed family of good ladders

The horizon is used to describe a finite probability space only. The
algorithm stops on its first nonadvance flag. No independence of the
adaptive row and column draws is asserted here. -/

abbrev Tape (n T : ℕ) (ε : ℝ) :=
  (i : Fin T) → Trials (budget n i.val ε) n

def tapeMass (n T : ℕ) (ε : ℝ) (z : Tape n T ε) :=
  ∏ i, (Stack.draws (1000*budget n i.val ε) n).mass (z i)

theorem tape_total (n T : ℕ) (ε : ℝ) : (∑ z, tapeMass n T ε z) = 1 := by
  unfold tapeMass
  rw [← Fintype.prod_sum]
  simp [Stack.draws]

def tapeLaw (n T : ℕ) (ε : ℝ) : Stack.History (Tape n T ε) :=
  ⟨tapeMass n T ε,fun _ => prod_nonneg (fun _ _ => (Stack.draws _ _).nn _),
    (tape_total n T ε).le⟩

theorem tape_marginal
    (bad : ∀ i : Fin T, Trials (budget n i.val ε) n → Prop) (j : Fin T) :
    (∑ z : Tape n T ε with bad j (z j), (tapeLaw n T ε).mass z) =
    ∑ x with bad j x, (Stack.draws (1000*budget n j.val ε) n).mass x := by
  let f (i : Fin T) (x : Trials (budget n i.val ε) n) :=
    if i ≠ j ∨ bad i x then (Stack.draws (1000*budget n i.val ε) n).mass x else 0
  have hval (z : Tape n T ε) :
      (if bad j (z j) then (tapeLaw n T ε).mass z else 0) = ∏ i, f i (z i) := by
    by_cases h : bad j (z j)
    · rw [ite_eq_left h,tapeLaw]
      dsimp only [tapeMass]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst i
        simp [f,h]
      · simp [f,hi]
    · rw [ite_eq_right h]
      exact (prod_eq_zero (mem_univ j) (by simp [f,h])).symm
  rw [sum_filter]
  simp_rw [hval]
  rw [← Fintype.prod_sum,prod_eq_single j]
  · simp [f,sum_filter]
  · intro i _ hi
    simp [f,hi,Stack.draws]
  · simp

def oneTrial (A : Mat n) (p : ℕ → Ladder n) (C k : ℕ) (κ ε : ℝ) (b : Vec n) (j : ℕ) :=
  let L := budget n j ε
  let B := base C L
  let e := roundExp n (nnz A) k
  let R := remaining κ e
  let f := (p j).raw A B R (depth B R) L (baseShift (scale n j) (raised κ e)) 0
  checked A f (Real.sqrt (scale n j)) (raised κ e) ε L b

def GoodSamples (A : Mat n) (p : ℕ → Ladder n) (C k : ℕ) (κ ε : ℝ) :=
  ∀ j, Reached A j →
    let B := base C (budget n j ε)
    let e := roundExp n (nnz A) k
    let R := remaining κ e
    ∃ D, (p j).Good A D B R (depth B R) (baseShift (scale n j) (raised κ e))

theorem oneTrial_spec {p : ℕ → Ladder n}
    (ha : A.PosDef) (hn : Normalized A) (hκ : 1 ≤ κ)
    (he : 0 < ε) (he' : ε < 1/2) (hC : 2 ≤ C)
    (hg : GoodSamples A p C k κ ε) (hj : Reached A j) (b : Vec n) :
    let L := budget n j ε
    let r := oneTrial A p C k κ ε b j
    (∀ z, (r z).val.1 = true → Reached A (j+1)) ∧
    (∀ z, (r z).val.2.1 = true → len2 (A *ᵥ (r z).val.2.2 - b) ≤ ε^2*len2 b) ∧
    (∑ z : Trials L n with (r z).val.1 = false ∧ (r z).val.2.1 = false,
       (Stack.draws (1000*L) n).mass z) ≤ 1 / (10^8 * (L:ℝ)^6) := by
  intro L r
  let B := base C L
  let e := roundExp n (nnz A) k
  let R := remaining κ e
  have hl : 1 ≤ L := by unfold L budget; omega
  have hb : 1 ≤ B := (by decide : 1 ≤ 4).trans (base_spec hC hl).1
  obtain ⟨D,hg'⟩ := hg j hj
  obtain ⟨h₁,h₂,-⟩ := ladder_result ha hn (raised_one hκ e) hb (remaining_pos κ e)
    hj he he' hg' b
  let f := (p j).raw A B R (depth B R) L (baseShift (scale n j) (raised κ e)) 0
  have hv (z) := checked_spec A f (Real.sqrt (scale n j)) (raised κ e) ε L b z
  refine ⟨h₁,fun z => (hv z).mp,le_trans ?_ h₂⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (Stack.draws _ n).nn z)
  intro z hz
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,h₃,lt_of_not_ge fun hh =>
    Bool.false_ne_true (h₄.symm.trans ((hv z).mpr hh))⟩

/-- The output at the first stopping trial passes its residual check
with probability at least .99 over all power signs, conditional on a fixed
family of ladders with the sample comparisons at every reachable scale.
T is an analysis horizon. It is not used by the stopping predicate. -/
theorem power_success {p : ℕ → Ladder n}
    (ha : A.PosDef) (hn : Normalized A) (hkn : k < n)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1))
    (he : 0 < ε) (he' : ε < 1/2) (hC : 2 ≤ C)
    (hg : GoodSamples A p C k κ ε) (hT : 13 * logScale A ε ≤ T) (b : Vec n) :
    let r := oneTrial A p C k κ ε b
    (99:ℝ)/100 ≤ ∑ z : Tape n T ε with
      (∃ j : Fin T, (∀ i : Fin T, i < j → (r i.val (z i)).val.1 = true) ∧
        (r j.val (z j)).val.1 = false ∧ (r j.val (z j)).val.2.1 = true ∧
        len2 (A *ᵥ (r j.val (z j)).val.2.2 - b) ≤ ε^2 * len2 b),
      (tapeLaw n T ε).mass z := by
  intro r
  let bad (i : Fin T) (x : Trials (budget n i.val ε) n) :=
    Reached A i.val ∧ (r i.val x).val.1 = false ∧ (r i.val x).val.2.1 = false
  let E (j _ : ℕ) : Finset (Tape n T ε) :=
    if h : j < T then univ.filter (fun z => bad ⟨j,h⟩ (z ⟨j,h⟩)) else ∅
  have hh (j : ℕ) (_hj : j < T) : 10+j ≤ budget n j ε := by unfold budget; omega
  refine success_union (tapeLaw n T ε) (tape_total _ _ _) T (fun j => budget n j ε)
    E hh ?_ _ ?_
  · intro j hj i _
    rw [show E j i = univ.filter (fun z : Tape n T ε => bad ⟨j,hj⟩ (z ⟨j,hj⟩)) by
      simp [E,hj]]
    refine le_trans ?_ ((tape_marginal bad ⟨j,hj⟩).le.trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (tapeLaw _ _ _).nn z)
      intro z hz
      simp only [mem_filter] at hz ⊢
      exact hz
    by_cases hr : Reached A j
    · simp only [bad,hr,true_and]
      exact (oneTrial_spec ha hn hκ he he' hC hg hr b).2.2
    · simp [bad,hr]
  · intro z hz
    let advance (i : ℕ) := if hi : i < T then (r i (z ⟨i,hi⟩)).val.1 else false
    have step (j : ℕ) (hj : Reached A j) (h : advance j = true) : Reached A (j+1) := by
      unfold advance at h
      split at h
      next h' => exact (oneTrial_spec ha hn hκ he he' hC hg hj b).1 (z ⟨j,h'⟩) h
      next => contradiction
    obtain ⟨j,hb,hj,hstop,hprev⟩ := stop_exists ha hn hkn htail he he' step
    have hj' : j < T := by
      have h : j+1 ≤ T := by exact_mod_cast hb.trans hT
      omega
    let v : Fin T := ⟨j,hj'⟩
    have hs : (r j (z v)).val.1 = false := by simpa only [advance,dite_eq_left hj'] using hstop
    have hp : (r j (z v)).val.2.1 = true := by
      by_contra! h
      have hevent : z ∈ E j 0 := by
        have hx : bad v (z v) := ⟨hj,hs,by simpa using h⟩
        simp only [E,dite_eq_left hj']
        exact mem_filter.mpr ⟨mem_univ _,hx⟩
      exact hz (mem_biUnion.mpr ⟨j,mem_range.mpr hj',mem_biUnion.mpr ⟨0,
        mem_range.mpr (by simp [budget]),hevent⟩⟩)
    refine mem_filter.mpr ⟨mem_univ _,v,?_,hs,hp,
      (oneTrial_spec ha hn hκ he he' hC hg hj b).2.1 (z v) hp⟩
    intro i hi
    simpa only [advance,dite_eq_left i.isLt] using hprev i.val hi

/-- The application part of every reached prefix, including its final
trial, is charged pathwise. This bound needs the integer caps on the
prefix, but no assumptions about whether any random estimates succeeded. -/
theorem prefix_bound {p : ℕ → Ladder n} {J : ℕ}
    (ha : A.PosDef) (hn : Normalized A) (hk : 1 ≤ k) (hkn : k < n)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1))
    (he : 0 < ε) (he' : ε < 1/2) (hC : 2000000 ≤ C) (hη : 0 < η)
    (hj : Reached A J) (hcut : e = roundExp n (nnz A) k) (hR : R = remaining κ e)
    (hs : ∀ i ≤ J, let L := budget n i ε
                   let B := base C L
                   let T := depth B R
                   Caps B R T L (nnz A) k ((p i).width T) ∧ SparseRows A (p i) T)
    (b : Vec n) (z : ∀ i, Trials (budget n i ε) n) :
    (∑ i ∈ range (J+1), let L := budget n i ε
                        let B := base C L
                        (applications A (p i) B R (depth B R) L (scale n i)
                          (raised κ e) ε b (z i):ℝ)) ≤
      factor C η * (13 * logScale A ε)^(exponent η + 1) * charge (nnz A) k κ η := by
  have hdet := (isUnit_iff_isUnit_det _).mp ha.isUnit
  have hN := Cubic.dim_le_nnz hdet
  have hdim : 0 < n := by omega
  let X := 13 * logScale A ε
  have hJ : ((J+1:ℕ):ℝ) ≤ X :=
    (Nat.cast_le.mpr (show J+1 ≤ budget n J ε by unfold budget; omega)).trans
      (budget_log hkn hdet hn htail hj he he')
  let a := factor C η * X^(exponent η) * charge (nnz A) k κ η
  have hx : 0 ≤ X := (Nat.cast_nonneg _).trans hJ
  have hp : 0 ≤ a := mul_nonneg (mul_nonneg (factor_nn _ _) (pow_nonneg hx _))
    (charge_nn _ _ hκ _)
  refine le_trans (sum_le_sum (g := fun _ => a) ?_) ?_
  · intro i hi
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨hc,hr⟩ := hs i hle
    obtain ⟨hl,hd,-⟩ := budget_spec hdim i he he'
    have hlog := budget_log hkn hdet hn htail
      (show Reached A i from fun m hm => hj m (by omega)) he he'
    refine (applications_bound hk hkn hN hκ hη hC hl hd hcut rfl hR rfl hc hr
      (scale_pos hdim i) ε b (z i)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog _) (factor_nn _ _)) (charge_nn _ _ hκ _)
  · rw [sum_const,card_range,nsmul_eq_mul,pow_succ]
    exact (mul_le_mul_of_nonneg_right hJ hp).trans_eq (by unfold a X; ring)

end KE01.Spd
