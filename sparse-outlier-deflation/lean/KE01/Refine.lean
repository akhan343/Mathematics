import KE01.RefineScalar

/-! # A fixed linear Chebyshev inverse approximation

The interval is expressed on the original coordinates by comparing Z to the
exact inverse of G. In the analysis alone, write G = RᵀR and diagonalize
R Z Rᵀ. This also works for noncommuting G and Z. -/

noncomputable section
open Matrix Finset
namespace KE01.Refine
open KE01.Power

variable {n m L : ℕ} {a b : ℝ} {G Z R : Mat n}

/-- Comparison with the inverse in quadratic form order. -/
def Interval (G Z : Mat n) (a b : ℝ) : Prop :=
  ∀ x, a * (x ⬝ᵥ (G⁻¹ *ᵥ x)) ≤ x ⬝ᵥ (Z *ᵥ x) ∧
    x ⬝ᵥ (Z *ᵥ x) ≤ b * (x ⬝ᵥ (G⁻¹ *ᵥ x))

/-- Unnormalized numerator rₘ(ZG) Z from the three-term recurrence. -/
def num (G Z : Mat n) (a b : ℝ) : ℕ → Mat n
  | 0 => 0
  | 1 => (2 / (b-a)) • Z
  | m+2 =>
    let Y := num G Z a b (m+1)
    (2*w a b 0) • Y - (4/(b-a)) • (Z * (G * Y)) +
      (4/(b-a) * den a b (m+1)) • Z - num G Z a b m

/-- Linear map produced by refinement. The equal-endpoint branch bypasses
the recurrence altogether. -/
def op (G Z : Mat n) (a b : ℝ) (m : ℕ) : Mat n :=
  if a = b then a⁻¹ • Z else (den a b m)⁻¹ • num G Z a b m

theorem factor (hg : G.PosDef) : ∃ R : Mat n, G = Rᵀ * R ∧ IsUnit R := by
  let U := hg.isHermitian.eigenvectorUnitary
  let v := hg.isHermitian.eigenvalues
  let d := fun i => Real.sqrt (v i)
  let D := diagonal d
  let R := D * (U : Mat n)ᵀ
  have hD : Dᵀ = D := by simp [D]
  have hd : D * D = diagonal v := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hg.eigenvalues_pos i).le
  have he : G = Rᵀ * R := by
    unfold R
    rw [transpose_mul, transpose_transpose, hD, ← Matrix.mul_assoc, Matrix.mul_assoc _ D D, hd]
    simpa only [U,v,Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hg.isHermitian.spectral_theorem
  exact ⟨R,he,isUnit_of_mul_isUnit_right (he ▸ hg.isUnit : IsUnit (Rᵀ * R))⟩

theorem transformed_pos (hz : Z.PosDef) (hr : IsUnit R) : (R * Z * Rᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hz.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hr)

private theorem inverse_action (hg : G.PosDef) (x : Vec n) : G *ᵥ (G⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hg.isUnit),one_mulVec]

theorem transformed_inverse (hg : G.PosDef) (he : G = Rᵀ * R) (hr : IsUnit R) :
    R * G⁻¹ * Rᵀ = 1 := by
  apply hr.mul_right_cancel
  rw [Matrix.mul_assoc, ← he, Matrix.mul_assoc, nonsing_inv_mul _
    ((isUnit_iff_isUnit_det G).mp hg.isUnit),Matrix.mul_one,Matrix.one_mul]

theorem transformed_interval (hg : G.PosDef) (he : G = Rᵀ * R) (hr : IsUnit R)
    (h : Interval G Z a b) (x : Vec n) :
    a * len2 x ≤ x ⬝ᵥ ((R * Z * Rᵀ) *ᵥ x) ∧
    x ⬝ᵥ ((R * Z * Rᵀ) *ᵥ x) ≤ b * len2 x := by
  have hs (W : Mat n) :
      (Rᵀ *ᵥ x) ⬝ᵥ (W *ᵥ (Rᵀ *ᵥ x)) = x ⬝ᵥ ((R * W * Rᵀ) *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x R, ← mulVec_transpose]
  have hx := h (Rᵀ *ᵥ x)
  rw [hs, hs, transformed_inverse hg he hr, one_mulVec] at hx
  exact hx

theorem eigen_interval (hg : G.PosDef) (he : G = Rᵀ * R) (hr : IsUnit R)
    (h : Interval G Z a b) (hp : (R * Z * Rᵀ).PosDef) (i : Fin n) :
    a ≤ hp.isHermitian.eigenvalues i ∧ hp.isHermitian.eigenvalues i ≤ b := by
  let v := (hp.isHermitian.eigenvectorBasis i).ofLp
  have h₁ := transformed_interval hg he hr h v
  have h₂ : v ⬝ᵥ ((R * Z * Rᵀ) *ᵥ v) = hp.isHermitian.eigenvalues i := by
    simpa [v] using (hp.isHermitian.eigenvalues_eq i).symm
  rw [eigen_unit hp i, mul_one, mul_one, h₂] at h₁
  exact h₁

theorem transform_dot (hg : G.PosDef) (he : G = Rᵀ * R) (x y : Vec n) :
    x ⬝ᵥ y = (R *ᵥ (G⁻¹ *ᵥ x)) ⬝ᵥ (R *ᵥ y) := by
  rw [← dotProduct_transpose_mulVec, dotProduct_comm, mulVec_mulVec _ Rᵀ,
    ← he, inverse_action hg]

/-- Orthogonal coordinates of a vector after applying the analytical factor R. -/
def coord (hp : (R * Z * Rᵀ).PosDef) (i : Fin n) (x : Vec n) :=
  coeff hp (R *ᵥ x) i

section
variable (hp : (R * Z * Rᵀ).PosDef) (i : Fin n)
private theorem czero : coord hp i 0 = 0 := by simp [coord,coeff]
private theorem cadd (x y : Vec n) : coord hp i (x+y) = coord hp i x + coord hp i y := by
  simp [coord,coeff,mulVec_add]
private theorem csub (x y : Vec n) : coord hp i (x-y) = coord hp i x - coord hp i y := by
  simp [coord,coeff,mulVec_sub]
private theorem csmul (t : ℝ) (x : Vec n) : coord hp i (t • x) = t * coord hp i x := by
  simp [coord,coeff,mulVec_smul]

private theorem cZG (he : G = Rᵀ * R) (x : Vec n) :
    coord hp i (Z *ᵥ (G *ᵥ x)) = hp.isHermitian.eigenvalues i * coord hp i x := by
  unfold coord
  rw [← coeff_apply, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x Rᵀ, ← he]

private theorem cZ (hg : G.PosDef) (he : G = Rᵀ * R) (x : Vec n) :
    coord hp i (Z *ᵥ x) = hp.isHermitian.eigenvalues i * coord hp i (G⁻¹ *ᵥ x) := by
  rw [← cZG hp i he, inverse_action hg]

/-- The recurrence computes a difference of Chebyshev values on each
transformed eigendirection. No division by an eigenvalue is required. -/
theorem num_coord (hg : G.PosDef) (he : G = Rᵀ * R) (x : Vec n) (a b : ℝ) (m : ℕ) :
    coord hp i (num G Z a b m *ᵥ x) =
      (den a b m - value a b m (hp.isHermitian.eigenvalues i)) *
      coord hp i (G⁻¹ *ᵥ x) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [num,den,czero]
  | one =>
    rw [num,smul_mulVec,csmul,cZ hp i hg he,den,value_one,value_one]
    unfold w
    ring
  | more m h₀ h₁ =>
    rw [num]
    dsimp only
    simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, csub,cadd,csmul,
      cZG hp i he, cZ hp i hg he, h₀,h₁]
    simp only [den, value_step, w]
    ring
end

def residual (a b : ℝ) (m : ℕ) (t : ℝ) :=
  if a = b then 0 else (den a b m)⁻¹ * value a b m t

theorem residual_bound (ha : 0 < a) (hab : a ≤ b) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hL : 1 ≤ L) (hm : 200*(L:ℝ)*Real.sqrt (b/a) ≤ m) :
    |residual a b m t| ≤ 1 / 2^(200*L) := by
  unfold residual
  split
  · rw [abs_zero]; positivity
  next h => exact residual_le ha (lt_of_le_of_ne hab h) hat htb hL hm

theorem error_coord (hg : G.PosDef) (he : G = Rᵀ * R) (hr : IsUnit R)
    (h : Interval G Z a b) (hp : (R * Z * Rᵀ).PosDef) (i : Fin n) (x : Vec n)
    (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    coord hp i ((op G Z a b m - G⁻¹) *ᵥ x) =
      -residual a b m (hp.isHermitian.eigenvalues i) * coord hp i (G⁻¹ *ᵥ x) := by
  rw [sub_mulVec,csub]
  by_cases ha' : a = b
  · obtain ⟨hl,hu⟩ := eigen_interval hg he hr h hp i
    have ht : hp.isHermitian.eigenvalues i = a := by linarith
    rw [op,ite_eq_left ha',residual,ite_eq_left ha',smul_mulVec,csmul,cZ hp i hg he,
      ht,inv_mul_cancel_left₀ ha.ne']
    ring
  · have hd := den_pos ha (lt_of_le_of_ne hab ha') m
    rw [op,ite_eq_right ha',residual,ite_eq_right ha',smul_mulVec,csmul,num_coord hp i hg he]
    field_simp
    ring

theorem error_dot (hg : G.PosDef) (he : G = Rᵀ * R) (hr : IsUnit R)
    (h : Interval G Z a b) (hp : (R * Z * Rᵀ).PosDef) (ha : 0 < a) (hab : a ≤ b)
    (m : ℕ) (x y : Vec n) :
    x ⬝ᵥ ((op G Z a b m - G⁻¹) *ᵥ y) =
      ∑ i, coord hp i (G⁻¹ *ᵥ x) *
        (-residual a b m (hp.isHermitian.eigenvalues i) * coord hp i (G⁻¹ *ᵥ y)) := by
  rw [transform_dot hg he, ← coeff_dot hp, dotProduct]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  exact error_coord hg he hr h hp i y ha hab m

theorem accurate (hg : G.PosDef) (hz : Z.PosDef) (ha : 0 < a) (hab : a ≤ b)
    (h : Interval G Z a b) (hL : 1 ≤ L) (hm : 200*(L:ℝ)*Real.sqrt (b/a) ≤ m) :
    Power.Accurate G (op G Z a b m) (1 / 2^(200*L)) := by
  obtain ⟨R,he,hr⟩ := factor hg
  have hp := transformed_pos hz hr
  have hd := error_dot hg he hr h hp ha hab m
  constructor
  · let E := op G Z a b m - G⁻¹
    have hs (x y : Vec n) : x ⬝ᵥ (E *ᵥ y) = y ⬝ᵥ (E *ᵥ x) := by
      unfold E
      rw [hd, hd y x]
      apply sum_congr rfl
      intros
      ring
    have hE : Eᵀ = E := by
      ext i j
      simpa only [mulVec_single_one,single_dotProduct,one_mul,transpose_apply,Matrix.col]
        using hs (Pi.single j 1) (Pi.single i 1)
    have hi : G⁻¹ᵀ = G⁻¹ := (isHermitian_iff_isSymm.mp hg.inv.isHermitian).eq
    unfold E at hE
    rw [transpose_sub, hi, sub_left_inj] at hE
    exact hE
  · intro x
    have hq : ∑ i, coord hp i (G⁻¹ *ᵥ x) ^ 2 = x ⬝ᵥ (G⁻¹ *ᵥ x) := by
      simp only [coord, coeff_len]
      exact (transform_dot hg he x (G⁻¹ *ᵥ x)).symm
    rw [hd, ← hq, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    obtain ⟨hl,hu⟩ := eigen_interval hg he hr h hp i
    have hb := residual_bound ha hab hl hu hL hm
    rw [abs_mul, abs_mul, abs_neg, mul_left_comm, ← sq, sq_abs]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem order_inverse {H : Mat n} {c : ℝ} (hg : G.PosDef) (hh : H.PosDef) (hc : 0 < c)
    (h : ∀ x, x ⬝ᵥ (G *ᵥ x) ≤ c * (x ⬝ᵥ (H *ᵥ x))) (x : Vec n) :
    x ⬝ᵥ (H⁻¹ *ᵥ x) ≤ c * (x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
  refine inv_transfer hh.inv hg hc ?_ x
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det H).mp hh.isUnit)]
  exact h

theorem quarter_bounds {H Q : Mat n} (hH : H.PosDef)
    (hq : Power.Accurate H Q (1/4)) :
    Q.PosDef ∧ Interval H Q (1/2) 2 := by
  have h₀ (x : Vec n) : 0 ≤ x ⬝ᵥ (H⁻¹ *ᵥ x) := by
    simpa using hH.inv.posSemidef.dotProduct_mulVec_nonneg x
  have he : Interval H Q (1/2) 2 := by
    intro x
    have hx := hq.2 x
    rw [sub_mulVec,dotProduct_sub,abs_le] at hx
    constructor <;> linarith only [hx.1,hx.2,h₀ x]
  refine ⟨PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hq.1) ?_,he⟩
  intro x hx
  have hpos : 0 < x ⬝ᵥ (H⁻¹ *ᵥ x) := by simpa using hH.inv.dotProduct_mulVec_pos hx
  simpa using lt_of_lt_of_le (by positivity) (he x).1

theorem endpoints {c g : ℝ} (hc : 1 ≤ c) (hg : 1 ≤ g) :
    0 < 1/(2*c*g) ∧ 1/(2*c*g) ≤ 2*c := by
  have hc' : 0 < c := by linarith
  have hg' : 0 < g := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h₂ : 1 ≤ 2*c := by linarith
  exact one_le_mul_of_one_le_of_one_le h₂ (one_le_mul_of_one_le_of_one_le h₂ hg)

theorem of_comparison {H Q : Mat n} {c g : ℝ}
    (hG : G.PosDef) (hH : H.PosDef) (hc : 1 ≤ c) (hg : 1 ≤ g) (hL : 1 ≤ L)
    (hq : Power.Accurate H Q (1/4))
    (h : ∀ x, x ⬝ᵥ (G *ᵥ x) ≤ c*(x ⬝ᵥ (H *ᵥ x)) ∧
      x ⬝ᵥ (H *ᵥ x) ≤ c*g*(x ⬝ᵥ (G *ᵥ x))) :
    Power.Accurate G (op G Q (1/(2*c*g)) (2*c) (degree (1/(2*c*g)) (2*c) L))
      (1 / 2^(200*L)) := by
  obtain ⟨ha,hab⟩ := endpoints hc hg
  obtain ⟨hp,hb⟩ := quarter_bounds hH hq
  refine accurate hG hp ha hab ?_ hL (degree_bounds ha hab L).1
  have hc' : 0 < c := by linarith
  have hg' : 0 < g := by linarith
  intro x
  constructor
  · refine le_trans ?_ (hb x).1
    have hu := order_inverse hH hG (by positivity : 0 < c*g) (fun y => (h y).2) x
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith only [hu]
  · refine (hb x).2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (order_inverse hG hH hc' (fun y => (h y).1) x)
      (by norm_num)

end KE01.Refine
