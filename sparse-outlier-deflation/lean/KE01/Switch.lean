import KE01.Power

/-! # Primal and dual shifted Gram inverses

A rectangular Woodbury switch takes one invocation of a linear inverse
approximation, together with two sparse matrix-vector products. The sharp
relative bound follows by retaining the identity term in the exact formula.
The ambient dimensions may be different, or zero. -/

noncomputable section
open Matrix Finset
namespace KE01.Switch
open KE01.Power

variable {m n : ℕ} {J : Stack.Rect m n} {Q : Mat n} {u θ M : ℝ}

def primal (J : Stack.Rect m n) (u : ℝ) := Jᵀ * J + u • (1 : Mat n)

def dual (J : Stack.Rect m n) (u : ℝ) := J * Jᵀ + u • (1 : Mat m)

def changeSide (J : Stack.Rect m n) (u : ℝ) (Q : Mat n) : Mat m :=
  u⁻¹ • (1 - J * Q * Jᵀ)

theorem primal_transpose (J : Stack.Rect m n) (u : ℝ) : primal Jᵀ u = dual J u := by
  simp [primal,dual]

theorem dual_transpose (J : Stack.Rect m n) (u : ℝ) : dual Jᵀ u = primal J u := by
  simp [primal,dual]

theorem primal_pos (J : Stack.Rect m n) (hu : 0 < u) : (primal J u).PosDef := by
  unfold primal
  rw [add_comm]
  apply (PosDef.one.smul hu).add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self J

theorem dual_pos (J : Stack.Rect m n) (hu : 0 < u) : (dual J u).PosDef := by
  rw [← primal_transpose]
  exact primal_pos _ hu

theorem dual_form (J : Stack.Rect m n) (u : ℝ) (x : Vec m) :
    x ⬝ᵥ (dual J u *ᵥ x) = len2 (Jᵀ *ᵥ x) + u * len2 x := by
  rw [dual, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_mulVec x J, ← mulVec_transpose]
  rfl

theorem switch_form (J : Stack.Rect m n) (u : ℝ) (Q : Mat n) (x : Vec m) :
    x ⬝ᵥ (changeSide J u Q *ᵥ x) =
      u⁻¹ * (len2 x - (Jᵀ *ᵥ x) ⬝ᵥ (Q *ᵥ (Jᵀ *ᵥ x))) := by
  rw [changeSide, smul_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_mulVec x J, ← mulVec_transpose]
  rfl

theorem switch_symmetric (J : Stack.Rect m n) (u : ℝ) (hq : Qᵀ = Q) :
    (changeSide J u Q)ᵀ = changeSide J u Q := by
  simp only [changeSide, transpose_smul, transpose_sub, transpose_one, transpose_mul,
    transpose_transpose, hq, Matrix.mul_assoc]

/-- Exact Woodbury identity with a positive shift and no rank restriction. -/
theorem exact_switch (J : Stack.Rect m n) (hu : 0 < u) :
    changeSide J u (primal J u)⁻¹ = (dual J u)⁻¹ := by
  have h : dual J u * J = J * primal J u := by
    simp only [primal, dual, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hg := (isUnit_iff_isUnit_det _).mp (primal_pos J hu).isUnit
  symm
  apply Matrix.inv_eq_right_inv
  rw [changeSide, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h, Matrix.mul_assoc J, mul_nonsing_inv _ hg, Matrix.mul_one]
  unfold dual
  rw [add_sub_cancel_left, inv_smul_smul₀ hu.ne']

/-- Inverse leverage of Jᵀx, retaining the exact subtracted term. -/
theorem complement (J : Stack.Rect m n) (hu : 0 < u) (x : Vec m) :
    (Jᵀ *ᵥ x) ⬝ᵥ ((primal J u)⁻¹ *ᵥ (Jᵀ *ᵥ x)) =
      len2 x - u * (x ⬝ᵥ ((dual J u)⁻¹ *ᵥ x)) := by
  rw [← exact_switch J hu, switch_form, mul_inv_cancel_left₀ hu.ne', sub_sub_cancel]

theorem error_form (J : Stack.Rect m n) (hu : 0 < u) (Q : Mat n) (x : Vec m) :
    x ⬝ᵥ ((changeSide J u Q - (dual J u)⁻¹) *ᵥ x) =
      -(u⁻¹ * ((Jᵀ *ᵥ x) ⬝ᵥ ((Q - (primal J u)⁻¹) *ᵥ (Jᵀ *ᵥ x)))) := by
  rw [← exact_switch J hu, sub_mulVec, dotProduct_sub, switch_form, switch_form,
    sub_mulVec, dotProduct_sub]
  ring

/-- Absolute quadratic error of the switched inverse. -/
theorem absolute_error (hu : 0 < u) (ht : 0 ≤ θ)
    (hq : Accurate (primal J u) Q θ) (x : Vec m) :
    |x ⬝ᵥ ((changeSide J u Q - (dual J u)⁻¹) *ᵥ x)| ≤ θ/u * len2 x := by
  have h := hq.2 (Jᵀ *ᵥ x)
  rw [complement J hu x] at h
  have hh : 0 ≤ x ⬝ᵥ ((dual J u)⁻¹ *ᵥ x) := by
    simpa using (dual_pos J hu).inv.posSemidef.dotProduct_mulVec_nonneg x
  rw [error_form J hu, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hu),
    div_eq_mul_inv, mul_comm θ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hu.le hh)) ht))
    (inv_pos.mpr hu).le

/-- Euclidean spectral norm, with rectangular source and target. -/
def opNorm (J : Stack.Rect m n) := ‖(toEuclideanLin J).toContinuousLinearMap‖

/-- A bound on the squared operator norm of a rectangular matrix. -/
def Bound (J : Stack.Rect m n) (M : ℝ) :=
  0 ≤ M ∧ ∀ x, len2 (J *ᵥ x) ≤ M * len2 x

theorem op_bound (J : Stack.Rect m n) : Bound J (opNorm J ^ 2) := by
  refine ⟨sq_nonneg _, fun x => ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have h : ‖toEuclideanLin J y‖ ≤ opNorm J * ‖y‖ :=
    (toEuclideanLin J).toContinuousLinearMap.le_opNorm y
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at he
  simpa [y, toEuclideanLin, toLpLin_apply, len2_sum] using he

theorem Bound.transpose (h : Bound J M) : Bound Jᵀ M := by
  refine ⟨h.1, fun x => ?_⟩
  let y := Jᵀ *ᵥ x
  have hy : len2 y = x ⬝ᵥ (J *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    rfl
  change len2 y ≤ _
  by_cases hz : len2 y = 0
  · rw [hz]
    exact mul_nonneg h.1 (len2_nonneg x)
  have hcs : len2 y ^ 2 ≤ len2 x * len2 (J *ᵥ y) := by
    rw [hy, len2_sum, len2_sum]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (len2_nonneg y) (Ne.symm hz))
  linarith only [hcs,mul_le_mul_of_nonneg_left (h.2 y) (len2_nonneg x)]

/-- Upper spectral bound for the dual shifted Gram yields a lower bound
for its inverse via the quadratic variational inequality. -/
theorem inverse_lower (hu : 0 < u) (hJ : Bound J M) (x : Vec m) :
    len2 x ≤ (M+u) * (x ⬝ᵥ ((dual J u)⁻¹ *ᵥ x)) := by
  have hc := add_pos_of_nonneg_of_pos hJ.1 hu
  have h := variational (dual_pos J hu) x x (M+u)
  rw [dual_form] at h
  have hh : x ⬝ᵥ x = len2 x := rfl
  rw [hh] at h
  apply le_of_mul_le_mul_left _ hc
  linarith only [h, hJ.transpose.2 x]

/-- Retaining the identity term in the exact formula sharpens the
usual θ(1 + M/u) comparison to θM/u. -/
theorem switch_sharp (hu : 0 < u) (ht : 0 ≤ θ) (hJ : Bound J M)
    (hq : Accurate (primal J u) Q θ) :
    Accurate (dual J u) (changeSide J u Q) (θ * (M/u)) := by
  refine ⟨switch_symmetric _ _ hq.1, fun x => ?_⟩
  have hb := hq.2 (Jᵀ *ᵥ x)
  rw [complement J hu x] at hb
  have hh : len2 x - u * (x ⬝ᵥ ((dual J u)⁻¹ *ᵥ x)) ≤
      M * (x ⬝ᵥ ((dual J u)⁻¹ *ᵥ x)) := by
    linarith only [inverse_lower hu hJ x]
  rw [error_form J hu, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hu)]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hh ht))
    (inv_pos.mpr hu).le).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

theorem relax {G : Mat n} (hg : G.PosDef) (hq : Accurate G Q θ)
    {η : ℝ} (h : θ ≤ η) : Accurate G Q η := by
  refine ⟨hq.1, fun x => (hq.2 x).trans (mul_le_mul_of_nonneg_right h ?_)⟩
  simpa using hg.inv.posSemidef.dotProduct_mulVec_nonneg x

theorem switch_bound (hu : 0 < u) (ht : 0 ≤ θ) (hJ : Bound J M)
    (hq : Accurate (primal J u) Q θ) :
    Accurate (dual J u) (changeSide J u Q) (θ * (1+M/u)) :=
  relax (dual_pos J hu) (switch_sharp hu ht hJ hq)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht)

/-- The two directions use the same squared operator norm. -/
theorem both_directions (J : Stack.Rect m n) (hu : 0 < u) (ht : 0 ≤ θ) :
    (∀ Q, Accurate (primal J u) Q θ →
      Accurate (dual J u) (changeSide J u Q) (θ * (1+opNorm J^2/u))) ∧
    (∀ B, Accurate (dual J u) B θ →
      Accurate (primal J u) (changeSide Jᵀ u B) (θ * (1+opNorm J^2/u))) := by
  constructor
  · exact fun _ hq => switch_bound hu ht (op_bound J) hq
  · intro B hb
    rw [← primal_transpose] at hb
    rw [← dual_transpose]
    exact switch_bound hu ht (op_bound J).transpose hb

/-- The sparse implementation invokes the supplied kernel once.
Its own field charge includes one reciprocal even if this was precomputed. -/
def applySwitch (J : Stack.Rect m n) (u : ℝ) (f : Vec n → Work (Vec n)) (x : Vec m) :
    Work (Vec m) :=
  let a := mv Jᵀ x
  let b := f a.val
  let c := mv J b.val
  ⟨u⁻¹ • (x - c.val), a.ops + b.ops + c.ops + 2*m + 1⟩

theorem switch_kernel (J : Stack.Rect m n) (hu : 0 < u)
    (f : Vec n → Work (Vec n)) (hf : ∀ y, (f y).val = Q *ᵥ y) (x : Vec m) :
    let w := applySwitch J u f x
    u ≠ 0 ∧ w.val = changeSide J u Q *ᵥ x ∧
    w.ops = (f (Jᵀ *ᵥ x)).ops + 4*nnz J + 2*m + 1 := by
  refine ⟨hu.ne', ?_, ?_⟩
  · simp only [applySwitch, mv_val, hf, changeSide, smul_mulVec,
      sub_mulVec, one_mulVec, ← mulVec_mulVec]
  · simp only [applySwitch, mv_ops, mv_val, nnz_trans]
    ring

/-! ## Constants in the sampled chain

Here d is the original square dimension. A stack can contain two selected
copies, so each rectangular dimension may be as large as 2d. -/

variable {d j L : ℕ}

/-- Magnitude bound for either a discarded entry weight or a retained
entry weighted by the reciprocal square root of its probability. -/
theorem weight_le (hd : 0 < d) {p w : ℝ} (hp : 1/(d:ℝ)^10 ≤ p)
    (hw : w = 0 ∨ w^2 = p⁻¹) : |w| ≤ (d:ℝ)^5 := by
  rcases hw with rfl|hw
  · rw [abs_zero]
    positivity
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, hw, ← pow_mul]
  change p⁻¹ ≤ (d:ℝ)^10
  rw [inv_le_iff_one_le_mul₀ hp', mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hp

theorem entry_le {a w v : ℝ} (ha : |a| ≤ 1) (hw : |w| ≤ (d:ℝ)^5)
    (hv : |v| ≤ (d:ℝ)^5) : |w*a*v| ≤ (d:ℝ)^10 := by
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (d:ℝ)^5*1*(d:ℝ)^5 := by gcongr
    _ = _ := by ring

def SizeBound (J : Stack.Rect m n) (d : ℕ) : Prop :=
  m ≤ 2*d ∧ n ≤ 2*d ∧ ∀ i j, |J i j| ≤ (d:ℝ)^10

/-- The crude squared norm bound 4d²² follows from the dimensions and
the weighted entry bound. No condition on sketch quality enters here. -/
theorem size_bound (h : SizeBound J d) : Bound J (4*(d:ℝ)^22) := by
  obtain ⟨hm,hn,hj⟩ := h
  have hm' : (m:ℝ) ≤ 2*d := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ 2*d := by exact_mod_cast hn
  have hrow (i : Fin m) : ∑ j, (J i j)^2 ≤ (2*(d:ℝ)) * ((d:ℝ)^10)^2 := by
    calc
      _ ≤ ∑ _ : Fin n, ((d:ℝ)^10)^2 := by
        refine sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hj i j) _
      _ = (n:ℝ) * ((d:ℝ)^10)^2 := by rw [sum_const,card_fin,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hn' (sq_nonneg _)
  refine ⟨by positivity,fun x => ?_⟩
  rw [len2_sum]
  calc
    _ ≤ ∑ _ : Fin m, (2*(d:ℝ)) * ((d:ℝ)^10)^2 * len2 x := by
      refine sum_le_sum fun i _ => ?_
      rw [len2_sum]
      exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_right (hrow i) (sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = (m:ℝ) * ((2*(d:ℝ)) * ((d:ℝ)^10)^2 * len2 x) := by
      rw [sum_const,card_fin,nsmul_eq_mul]
    _ ≤ (2*(d:ℝ)) * ((2*(d:ℝ)) * ((d:ℝ)^10)^2 * len2 x) :=
      mul_le_mul_of_nonneg_right hm' (mul_nonneg (by positivity) (len2_nonneg x))
    _ = _ := by ring

theorem scale_accuracy (hd : 0 < d) (hL : 1 ≤ L) (hj : j ≤ L)
    (hdim : d ≤ 2^L) (hu : scale d j ≤ u) :
    1/(2:ℝ)^(200*L) * (1 + 4*(d:ℝ)^22/u) ≤ 1/4 := by
  have hp : 0 < u := (scale_pos hd j).trans_le hu
  have hn : (d:ℝ) ≤ 2^L := by exact_mod_cast hdim
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 1 ≤ 4^L*u := by
    have ha := (div_le_iff₀ (by positivity : (0:ℝ)<4^j)).mp hu
    rw [mul_comm]
    exact (one_le_pow₀ hd' (n:=2)).trans
      (ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hp.le))
  have h₂ : 4*(d:ℝ)^22/u ≤ 2^(2+24*L) := by
    calc
      _ ≤ (4*(d:ℝ)^22)*4^L := by
        rw [div_le_iff₀ hp, mul_assoc]
        exact le_mul_of_one_le_right (by positivity) h₁
      _ ≤ (4*(2:ℝ)^(L*22))*4^L := by
        rw [pow_mul]
        gcongr
      _ = _ := by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  have h₃ : (8:ℝ)*2^(2+24*L) ≤ 2^(200*L) := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₄ : (1:ℝ) ≤ 2^(2+24*L) := one_le_pow₀ (by norm_num)
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [h₂,h₃,h₄]

/-- The same accuracy is sufficient for the rectangular leverage
probe estimates on the augmented dimension. -/
theorem probe_accuracy (hL : 1 ≤ L) (hdim : d ≤ 2^L) (hm : m ≤ 2*d) (hn : n ≤ 2*d) :
    ((1:ℝ)/2^(200*L))^2 * ((m+n:ℕ):ℝ) ≤ 1/400 := by
  have h₁ : ((m+n:ℕ):ℝ) ≤ 4*2^L := by
    have hb : m+n ≤ 4*2^L := by omega
    exact_mod_cast hb
  have h₂ : (1600:ℝ)*2^L ≤ (2^(200*L))^2 := by
    refine (mul_le_mul_of_nonneg_right (by norm_num : (1600:ℝ) ≤ 2^11)
      (by positivity : (0:ℝ) ≤ 2^L)).trans ?_
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [h₁,h₂]

/-- Both transitions used in the chain preserve a constant accuracy
bound at any shift no smaller than the current trial scale. -/
theorem both_quarter (hd : 0 < d) (hL : 1 ≤ L) (hj : j ≤ L)
    (hdim : d ≤ 2^L) (hu : scale d j ≤ u) (hJ : SizeBound J d) :
    let θ := 1 / (2:ℝ)^(200*L)
    (∀ Q, Accurate (primal J u) Q θ →
      Accurate (dual J u) (changeSide J u Q) (1/4)) ∧
    (∀ B, Accurate (dual J u) B θ →
      Accurate (primal J u) (changeSide Jᵀ u B) (1/4)) := by
  intro θ
  have hp := (scale_pos hd j).trans_le hu
  have ht : 0 ≤ θ := by unfold θ; positivity
  have hb := scale_accuracy hd hL hj hdim hu
  constructor
  · exact fun _ hq => relax (dual_pos J hp) (switch_bound hp ht (size_bound hJ) hq) hb
  · intro B hq
    rw [← primal_transpose] at hq
    rw [← dual_transpose]
    exact relax (dual_pos Jᵀ hp) (switch_bound hp ht (size_bound hJ).transpose hq) hb

end KE01.Switch
