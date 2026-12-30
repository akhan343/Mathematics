import KE01.Kernel

/-! # Inverting positive definite matrices at the multiplication exponent

The parameter `Fast` supplies only a square multiplication kernel and its
uniform field-operation bound in positive dimensions.  A larger constant
absorbs finitely many small dimensions.  The reduction uses identity
padding, two recursive inversions, six products of half size, and four
entrywise operations per block position.  Reindexing and copying entries
cost no field operations.  The zero-dimensional case is handled separately.
-/
noncomputable section
open Matrix
namespace KE01

/-- The allowed square multiplication premise. The exponent is an attained
bound on one specified algorithm, with no claim about an infimum. -/
structure Fast (ω C : ℝ) where
  mul : ∀ {m : ℕ}, Mat m → Mat m → Work (Mat m)
  spec : ∀ {m : ℕ}, 0 < m → ∀ A B : Mat m,
    (mul A B).val = A * B ∧ ((mul A B).ops : ℝ) ≤ C * (m:ℝ)^ω

namespace Fast
variable {ω C : ℝ} {m n : ℕ} (f : Fast ω C)

theorem constant_nonneg (f : Fast ω C) : 0 ≤ C := by
  have h := (f.spec (by decide : 0 < 1) 0 0).2
  simpa using (Nat.cast_nonneg _).trans h

section Blocks

variable {A : Mat m} {B : Matrix (Fin m) (Fin n) ℝ}
    {J : Matrix (Fin n) (Fin m) ℝ} {D : Mat n}

theorem first_pos (h : (fromBlocks A B J D).PosDef) : A.PosDef :=
  h.submatrix Sum.inl_injective

theorem schur_pos (h : (fromBlocks A B J D).PosDef) :
    (D - J * A⁻¹ * B).PosDef := by
  have ha := first_pos h
  let := ha.isUnit.invertible
  have hj : Bᴴ = J := by
    have he := h.isHermitian.eq
    rw [fromBlocks_conjTranspose] at he
    exact congrArg Matrix.toBlocks₂₁ he
  have hs : (D - J * A⁻¹ * B).PosSemidef := by
    rw [← hj, ← PosDef.fromBlocks₁₁ _ _ ha, hj]
    exact h.posSemidef
  apply hs.posDef_iff_isUnit.mpr
  simpa only [invOf_eq_nonsing_inv] using isUnit_fromBlocks_iff_of_invertible₁₁.mp h.isUnit

theorem blocks_inv (h : (fromBlocks A B J D).PosDef) :
    (fromBlocks A B J D)⁻¹ =
      let S := (D - J * A⁻¹ * B)⁻¹
      fromBlocks (A⁻¹ + A⁻¹ * B * S * (J * A⁻¹))
        (-(A⁻¹ * B * S)) (-(S * (J * A⁻¹))) S := by
  let := (first_pos h).isUnit.invertible
  let := h.isUnit.invertible
  let : Invertible (D - J * ⅟A * B) :=
    (isUnit_fromBlocks_iff_of_invertible₁₁.mp h.isUnit).invertible
  simpa only [invOf_eq_nonsing_inv, Matrix.mul_assoc] using invOf_fromBlocks₁₁_eq A B J D

theorem pad_pos (h : A.PosDef) (n : ℕ) :
    (fromBlocks A 0 0 (1 : Mat n)).PosDef := by
  let := h.isUnit.invertible
  have hs : (fromBlocks A 0 0 (1 : Mat n)).PosSemidef := by
    have ht := PosDef.fromBlocks₁₁ (0 : Matrix (Fin m) (Fin n) ℝ) (1 : Mat n) h
    simpa using ht.mpr (by simpa using (PosDef.one (n := Fin n) (R := ℝ)).posSemidef)
  apply hs.posDef_iff_isUnit.mpr
  apply isUnit_fromBlocks_iff_of_invertible₁₁.mpr
  simp

theorem pad_inv (h : A.PosDef) (n : ℕ) :
    ((fromBlocks A 0 0 (1 : Mat n))⁻¹).toBlocks₁₁ = A⁻¹ := by
  rw [blocks_inv (pad_pos h n)]
  simp

end Blocks

/-- Base of the recursion. One reciprocal, with a positive divisor for SPD
inputs. -/
def scalar (A : Mat 1) : Work (Mat 1) :=
  ⟨Matrix.of fun _ _ => quotient 1 (A 0 0), 1⟩

theorem scalar_val {A : Mat 1} (h : A.PosDef) : (scalar A).val = A⁻¹ := by
  have hp : 0 < A 0 0 := h.diag_pos
  symm
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, scalar, hp.ne', one_div]

/-- Solve the two diagonal subproblems and assemble the full inverse.
A subtraction of blocks, an addition and two negations cost `4*m^2`. -/
def step (recInv : Mat m → Work (Mat m)) (A B J D : Mat m) :
    Work (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :=
  let a := recInv A
  let u := f.mul a.val B
  let v := f.mul J a.val
  let p := f.mul v.val B
  let s := recInv (D - p.val)
  let w := f.mul u.val s.val
  let t := f.mul s.val v.val
  let y := f.mul w.val v.val
  ⟨fromBlocks (a.val + y.val) (-w.val) (-t.val) s.val,
    a.ops + s.ops + u.ops + v.ops + p.ops + w.ops + t.ops + y.ops + 4*m^2⟩

theorem step_val (hm : 0 < m) (g : Mat m → Work (Mat m))
    (hg : ∀ X : Mat m, X.PosDef → (g X).val = X⁻¹)
    (A B J D : Mat m) (h : (fromBlocks A B J D).PosDef) :
    (f.step g A B J D).val = (fromBlocks A B J D)⁻¹ := by
  have hm' (X Y : Mat m) := (f.spec hm X Y).1
  simp only [step, hm', hg A (first_pos h), hg _ (schur_pos h), blocks_inv h]

/-- The coefficient in the recurrence for dyadic dimensions. -/
def bound (C : ℝ) : ℝ := 3*C + 4

private theorem charge (hω : 2 < ω) (hc : 0 ≤ C) (x : ℝ) (hx : 1 ≤ x) :
    bound C*x^ω + bound C*x^ω + C*x^ω + C*x^ω + C*x^ω + C*x^ω + C*x^ω +
      C*x^ω + 4*x^2 ≤ bound C * (x*2)^ω := by
  have hx0 : 0 ≤ x := by linarith
  have hp : x^2 ≤ x^ω := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; exact hω.le)
  have h2 : (4 : ℝ) ≤ (2:ℝ)^ω := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hω.le
    norm_num at h
    exact h
  rw [Real.mul_rpow hx0 (by norm_num)]
  unfold bound
  calc
    _ ≤ (3*C+4) * (x^ω * 4) := by linarith [show 0 ≤ x^ω by positivity]
    _ ≤ _ := by gcongr

/-- Cost bound even when the input is not positive definite. -/
theorem step_cost (hω : 2 < ω) (hm : 0 < m) (g : Mat m → Work (Mat m))
    (hg : ∀ X : Mat m, ((g X).ops : ℝ) ≤ bound C * (m:ℝ)^ω)
    (A B J D : Mat m) :
    ((f.step g A B J D).ops : ℝ) ≤ bound C * ((m:ℝ) * 2)^ω := by
  have hp (X Y : Mat m) := (f.spec hm X Y).2
  apply le_trans _ (charge hω f.constant_nonneg m (by exact_mod_cast hm))
  dsimp only [step]
  push_cast
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (hg _) (hg _)) (hp _ _)) (hp _ _))
      (hp _ _)) (hp _ _)) (hp _ _)) (hp _ _)) le_rfl

/-- Partition the coordinates into equal halves. -/
def halves (t : ℕ) : Fin (2^t) ⊕ Fin (2^t) ≃ Fin (2^(t+1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_two]))

def dyadic (f : Fast ω C) : (t : ℕ) → Mat (2^t) → Work (Mat (2^t))
  | 0 => scalar
  | t+1 => fun A =>
    let e := halves t
    let M := A.submatrix e e
    let y := f.step (dyadic f t) M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
    ⟨y.val.submatrix e.symm e.symm, y.ops⟩

theorem dyadic_val (t : ℕ) (A : Mat (2^t)) (h : A.PosDef) :
    (f.dyadic t A).val = A⁻¹ := by
  induction t with
  | zero => exact scalar_val h
  | succ t ih =>
    let e := halves t
    let M := A.submatrix e e
    have hm : (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).PosDef := by
      rw [fromBlocks_toBlocks]
      exact h.submatrix e.injective
    dsimp only [dyadic]
    rw [step_val _ (by positivity) _ ih _ _ _ _ hm, fromBlocks_toBlocks,
      inv_submatrix_equiv, submatrix_submatrix]
    ext i j
    simp [e]

theorem dyadic_cost (hω : 2 < ω) (t : ℕ) (A : Mat (2^t)) :
    ((f.dyadic t A).ops : ℝ) ≤ bound C * ((2^t : ℕ):ℝ)^ω := by
  induction t with
  | zero =>
    have hc := f.constant_nonneg
    norm_num [dyadic, scalar, bound]
    linarith
  | succ t ih =>
    simp only [dyadic]
    exact (f.step_cost hω (by positivity) _ ih _ _ _ _).trans_eq (by
      simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat])


/-- Number of coordinates after padding. -/
abbrev order (m : ℕ) := 2 ^ Nat.clog 2 m

theorem order_bound (hm : 0 < m) : order m ≤ 2*m := by
  by_cases h : m = 1
  · simp [order, h]
  have hc := Nat.pow_pred_clog_lt_self 2 (show 1 < m by omega)
  unfold order
  rw [Nat.pred_eq_sub_one] at hc
  calc
    _ ≤ 2 ^ (Nat.clog 2 m - 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2*m := by rw [pow_succ]; omega

def padding (m : ℕ) : Fin m ⊕ Fin (order m - m) ≃ Fin (order m) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_pow_clog (by decide) m)))

def padded (A : Mat m) : Mat (order m) :=
  (fromBlocks A 0 0 (1 : Mat (order m - m))).submatrix (padding m).symm (padding m).symm

theorem padded_pos {A : Mat m} (h : A.PosDef) : (padded A).PosDef :=
  (pad_pos h (order m - m)).submatrix (padding m).symm.injective

/-- Inversion by padding with identity, using the dyadic algorithm and
returning just the leading block. The zero-dimensional input costs zero. -/
def invert (A : Mat m) : Work (Mat m) :=
  if m = 0 then ⟨0, 0⟩ else
    let y := f.dyadic (Nat.clog 2 m) (padded A)
    ⟨(y.val.submatrix (padding m) (padding m)).toBlocks₁₁, y.ops⟩

theorem invert_val (A : Mat m) (h : A.PosDef) : (f.invert A).val = A⁻¹ := by
  by_cases hm : m = 0
  · subst m
    ext i
    exact Fin.elim0 i
  simp only [invert, ite_eq_right hm, f.dyadic_val _ _ (padded_pos h)]
  have hrev : ((padded A)⁻¹).submatrix (padding m) (padding m) =
      (fromBlocks A 0 0 (1 : Mat (order m - m)))⁻¹ := by
    rw [padded, inv_submatrix_equiv, submatrix_submatrix]
    ext i j
    simp
  rw [hrev, pad_inv h]

/-- The operations bound, uniform also on matrices outside the promise. -/
theorem invert_cost (hω : 2 < ω) (A : Mat m) :
    ((f.invert A).ops : ℝ) ≤ ((3*C+4)*(2:ℝ)^ω)*(m:ℝ)^ω := by
  have hc := f.constant_nonneg
  by_cases hm : m = 0
  · simp only [invert, ite_eq_left hm, Nat.cast_zero]
    positivity
  simp only [invert, ite_eq_right hm]
  apply (f.dyadic_cost hω _ _).trans
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  unfold bound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (show 0 ≤ ω by linarith)
  exact_mod_cast order_bound (Nat.pos_of_ne_zero hm)

/-- Inversion at an arbitrary attained multiplication exponent. -/
theorem invert_spec (hω : 2 < ω) (A : Mat m) (hA : A.PosDef) :
    (f.invert A).val = A⁻¹ ∧ ((f.invert A).ops : ℝ) ≤ ((3*C+4)*(2:ℝ)^ω)*(m:ℝ)^ω :=
  ⟨f.invert_val A hA, f.invert_cost hω A⟩


/-- Positivity at every scalar division in the recursive calls. Inspect
the computed Schur update, so that the predicate follows the actual path
of the code even off its correctness domain. This predicate places no
extra condition on the internals of the supplied multiplication routine. -/
def safePivots (f : Fast ω C) : (t : ℕ) → Mat (2^t) → Prop
  | 0 => fun A => 0 < A 0 0
  | t+1 => fun A =>
    let M := A.submatrix (halves t) (halves t)
    let a := f.dyadic t M.toBlocks₁₁
    let v := f.mul M.toBlocks₂₁ a.val
    let p := f.mul v.val M.toBlocks₁₂
    safePivots f t M.toBlocks₁₁ ∧ safePivots f t (M.toBlocks₂₂ - p.val)

theorem safePivots_of_pos (t : ℕ) (A : Mat (2^t)) (h : A.PosDef) :
    f.safePivots t A := by
  induction t with
  | zero => exact h.diag_pos
  | succ t ih =>
    let M := A.submatrix (halves t) (halves t)
    have hm : (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).PosDef := by
      rw [fromBlocks_toBlocks]
      exact h.submatrix (halves t).injective
    have hprod (X Y : Mat (2^t)) := (f.spec (by positivity) X Y).1
    dsimp only [safePivots]
    rw [hprod, hprod, f.dyadic_val t _ (first_pos hm)]
    exact ⟨ih _ (first_pos hm), ih _ (schur_pos hm)⟩

theorem safePivots_padded {A : Mat m} (h : A.PosDef) :
    f.safePivots (Nat.clog 2 m) (padded A) :=
  f.safePivots_of_pos _ _ (padded_pos h)

/-- One dense right-hand side after inversion. -/
def solve (A : Mat m) (b : Vec m) : Work (Vec m) :=
  let y := f.invert A
  let z := dense y.val b
  ⟨z.val, y.ops + z.ops⟩

theorem solve_spec (hω : 2 < ω) (A : Mat m) (hA : A.PosDef) (b : Vec m) :
    A *ᵥ (f.solve A b).val = b ∧
      ((f.solve A b).ops : ℝ) ≤ ((3*C+4)*(2:ℝ)^ω + 2)*(m:ℝ)^ω := by
  constructor
  · simp only [solve, dense, f.invert_val A hA, mulVec_mulVec,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  · dsimp only [solve, dense]
    push_cast
    rw [add_mul _ 2]
    apply add_le_add (f.invert_cost hω A)
    by_cases hm : m = 0
    · simp only [hm, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      positivity
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.pos_of_ne_zero hm) (by norm_num; exact hω.le)


/-- An explicit witness to the multiplication premise at exponent three.
In each entry, sum `m` products starting at zero. -/
def cubic : Fast 3 2 where
  mul := fun {m : ℕ} A B =>
    ⟨Matrix.of fun i j => ∑ k, A i k * B k j, m*m*(2*m)⟩
  spec := by
    intro m _ A B
    refine ⟨rfl, ?_⟩
    push_cast
    norm_num
    exact le_of_eq (by ring)

section Width
variable {r k L : ℕ} {N : ℝ}

/-- Raise the sketch cap to an attained exponent and absorb the extra
column at `k = 0` into the input size. Only the logarithmic exponent
is rounded up. -/
theorem width_pow (hω : 2 < ω) (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hr : r ≤ 10^20 * (k+1) * L^8) :
    (r:ℝ)^ω ≤ (2*10^20:ℝ)^ω * (L:ℝ)^(8*⌈ω⌉₊) * (N+(k:ℝ)^ω) := by
  have hw : 0 < ω := by linarith
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hu : (r:ℝ) ≤ (2*10^20:ℝ)*L^8*(max 1 (k:ℝ)) := by
    have hr' : (r:ℝ) ≤ 10^20*((k:ℝ)+1)*L^8 := by exact_mod_cast hr
    refine hr'.trans ?_
    rw [show (2*10^20:ℝ)*(L:ℝ)^8*max 1 (k:ℝ) =
      10^20*(max 1 (k:ℝ)+max 1 (k:ℝ))*L^8 by ring]
    gcongr
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hw.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_mul, ← Real.rpow_natCast _ ⌈ω⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h1) (Nat.le_ceil _)
  · by_cases h : 1 ≤ (k:ℝ)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by linarith)
    rw [max_eq_left (le_of_not_ge h), Real.one_rpow]
    exact hN.trans (le_add_of_nonneg_right (by positivity))

def setupCoeff (ω C : ℝ) := ((3*C+4)*(2:ℝ)^ω)*(2*10^20:ℝ)^ω

theorem invert_setup (hω : 2 < ω) (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hr : r ≤ 10^20 * (k+1) * L^8) (A : Mat r) :
    ((f.invert A).ops : ℝ) ≤ setupCoeff ω C * (L:ℝ)^(8*⌈ω⌉₊) * (N+(k:ℝ)^ω) := by
  have hc := f.constant_nonneg
  apply (f.invert_cost hω A).trans
  unfold setupCoeff
  rw [mul_assoc _ _ ((L:ℝ)^_), mul_assoc _ _ (N+_)]
  exact mul_le_mul_of_nonneg_left (width_pow hω hL hN hr) (by positivity)


theorem width_sq (hω : 2 < ω) (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hr : r ≤ 10^20 * (k+1) * L^8) :
    (r:ℝ)^2 ≤ (2*10^20:ℝ)^ω * (L:ℝ)^(8*⌈ω⌉₊) * (N+(k:ℝ)^ω) := by
  apply le_trans _ (width_pow hω hL hN hr)
  by_cases h : r = 0
  · simp [h, Real.zero_rpow (show ω ≠ 0 by linarith)]
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Nat.pos_of_ne_zero h) (by norm_num; exact hω.le)

def combinedCoeff (ω C U : ℝ) :=
  U * (1 + (2*10^20:ℝ)^ω) + setupCoeff ω C

/-- Combine any separately established field-operation charge linear
in the input and in the number of core entries, up to powers of the
logarithmic clock, with the inversion charge. -/
theorem uniform_setup {B U : ℝ} {d : ℕ} (hω : 2 < ω) (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hr : r ≤ 10^20 * (k+1) * L^8) (hU : 0 ≤ U)
    (hB : B ≤ U * (L:ℝ)^d * (N+(r:ℝ)^2)) (A : Mat r) :
    B + ((f.invert A).ops : ℝ) ≤ combinedCoeff ω C U *
      (L:ℝ)^(d+8*⌈ω⌉₊) * (N+(k:ℝ)^ω) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hn : 0 ≤ N := by linarith
  have hc := f.constant_nonneg
  have hn' : N ≤ (L:ℝ)^(8*⌈ω⌉₊) * (N+(k:ℝ)^ω) :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1))
  have hB' := hB.trans (mul_le_mul_of_nonneg_left
    (add_le_add hn' (width_sq hω hL hN hr)) (by positivity))
  have hinv := (f.invert_setup hω hL hN hr A).trans
    (le_mul_of_one_le_left (by unfold setupCoeff; positivity) (one_le_pow₀ h1 (n:=d)))
  apply (add_le_add hB' hinv).trans_eq
  unfold combinedCoeff
  rw [pow_add]
  ring


/-- A setup estimate with the same coefficient as the outer solver.
The quadratic part is bounded directly before applying the attained
multiplication exponent to the inverse. -/
theorem packed_setup {B : ℝ} (hω : 2 < ω) (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hr : r ≤ 10^20 * (k+1) * L^8)
    (hB : B ≤ 10^8 * (L:ℝ)^2 * (N+(r:ℝ)^2)) (A : Mat r) :
    B + ((f.invert A).ops : ℝ) ≤ (10^60 + setupCoeff ω C) *
      (L:ℝ)^(18+8*⌈ω⌉₊) * (N+(k:ℝ)^ω) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hn : 0 ≤ N := by linarith
  have hc := f.constant_nonneg
  have hk : ((k:ℝ)+1)^2 ≤ 4*(N+(k:ℝ)^ω) := by
    by_cases hz : k = 0
    · rw [hz,Nat.cast_zero,Real.zero_rpow (by linarith : ω ≠ 0)]
      linarith
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hh : (k:ℝ)^2 ≤ (k:ℝ)^ω := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num; exact hω.le)
    nlinarith
  have hr' : (r:ℝ)^2 ≤ 10^40*(4*(N+(k:ℝ)^ω))*(L:ℝ)^16 := by
    have hs : (r:ℝ) ≤ 10^20 * ((k:ℝ)+1) * (L:ℝ)^8 := by exact_mod_cast hr
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)
  have hn' : N ≤ (L:ℝ)^16 * (N+(k:ℝ)^ω) :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1))
  have hB' : B ≤ 10^60 * (L:ℝ)^(18+8*⌈ω⌉₊) * (N+(k:ℝ)^ω) := by
    refine (hB.trans (mul_le_mul_of_nonneg_left (add_le_add hn' hr') (by positivity))).trans ?_
    calc
      _ = (10^8*(1+4*10^40)) * (L:ℝ)^18 * (N+(k:ℝ)^ω) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  rw [add_mul, add_mul]
  apply add_le_add hB'
  refine (f.invert_setup hω hL hN hr A).trans ?_
  have hu : 0 ≤ setupCoeff ω C := by unfold setupCoeff; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (by omega)) hu) (by positivity)

end Width

end Fast
end KE01
