import KE01.StackApplications

/-! # Finite Rademacher probes

Each probability space below explicitly enumerates independent fair bits.
No assumption of a continuous random generator enters the moment estimates. -/

noncomputable section
open Matrix Finset
namespace KE01.Stack

variable {m n : ℕ}

def signs (s : Fin n → Bool) : Vec n := fun i => if s i then 1 else -1

def fair (n : ℕ) : History (Fin n → Bool) where
  mass _ := ((2 : ℝ)^n)⁻¹
  nn _ := by positivity
  total := by simp

theorem fair_total : (fair n).avg (fun _ => 1) = 1 := by
  simp [History.avg, fair]

theorem fair_const (a : ℝ) : (fair n).avg (fun _ => a) = a := by
  simpa only [mul_one, fair_total] using
    (fair n).scale a (fun _ => 1)

private theorem split_sign (f : (Fin (n+1) → Bool) → ℝ) :
    (fair (n+1)).avg f = (fair n).avg (fun s =>
      (f (Fin.cons (α := fun _ => Bool) true s) +
       f (Fin.cons (α := fun _ => Bool) false s))/2) := by
  simp only [History.avg, fair]
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  change ((2:ℝ)^(n+1))⁻¹ * f (Fin.cons (α := fun _ => Bool) true s) +
    ((2:ℝ)^(n+1))⁻¹ * f (Fin.cons (α := fun _ => Bool) false s) = _
  rw [pow_succ, _root_.mul_inv_rev]
  ring

private theorem dot_sign (x : Vec (n+1)) (b : Bool) (s : Fin n → Bool) :
    x ⬝ᵥ signs (Fin.cons (α := fun _ => Bool) b s) =
      x 0 * (if b then 1 else -1) + (fun i => x (Fin.succ i)) ⬝ᵥ signs s := by
  simp only [dotProduct, Fin.sum_univ_succ, signs, Fin.cons_zero, Fin.cons_succ]

theorem fair_moments (x : Vec n) :
    (fair n).avg (fun s => (x ⬝ᵥ signs s)^2) = len2 x ∧
    (fair n).avg (fun s => (x ⬝ᵥ signs s)^4) ≤ 3 * len2 x ^ 2 := by
  induction n with
  | zero => simp [len2, History.avg, dotProduct]
  | succ n ih =>
    let y : Vec n := fun i => x (Fin.succ i)
    have hl : len2 x = x 0 ^ 2 + len2 y := by rw [len2_sum, Fin.sum_univ_succ, len2_sum]
    have hm (s : Fin n → Bool) :
        ((x ⬝ᵥ signs (Fin.cons (α := fun _ => Bool) true s))^2 +
         (x ⬝ᵥ signs (Fin.cons (α := fun _ => Bool) false s))^2)/2 =
        x 0 ^ 2 + (y ⬝ᵥ signs s)^2 := by
      simp only [dot_sign, Bool.false_eq_true, ↓reduceIte, y]
      ring
    have hf (s : Fin n → Bool) :
        ((x ⬝ᵥ signs (Fin.cons (α := fun _ => Bool) true s))^4 +
         (x ⬝ᵥ signs (Fin.cons (α := fun _ => Bool) false s))^4)/2 =
        x 0 ^ 4 + 6 * x 0 ^ 2 * (y ⬝ᵥ signs s)^2 + (y ⬝ᵥ signs s)^4 := by
      simp only [dot_sign, Bool.false_eq_true, ↓reduceIte, y]
      ring
    obtain ⟨h₂,h₄⟩ := ih y
    constructor
    · rw [split_sign]
      simp only [hm, History.add, fair_const, h₂, hl]
    · rw [split_sign]
      simp only [hf, History.add, fair_const, History.scale, h₂, hl]
      linarith only [h₄, show (0:ℝ) ≤ x 0 ^ 4 by positivity]


/-- The inverse-power starting vector has constant overlap with any
fixed unit vector with probability at least 1/12. -/
theorem fair_overlap (x : Vec n) (hx : len2 x = 1) :
    (1:ℝ)/12 ≤ ∑ s with 1/2 ≤ (x ⬝ᵥ signs s)^2, (fair n).mass s := by
  let I := fun s : Fin n → Bool => if 1/2 ≤ (x ⬝ᵥ signs s)^2 then (1:ℝ) else 0
  have hi : (fair n).avg I = ∑ s with 1/2 ≤ (x ⬝ᵥ signs s)^2, (fair n).mass s := by
    simp [I, History.avg, sum_filter, mul_ite]
  have hb (s : Fin n → Bool) :
      (x ⬝ᵥ signs s)^2 ≤ 1/2 + (1/12) * (x ⬝ᵥ signs s)^4 + 3 * I s := by
    unfold I
    split
    · linarith only [sq_nonneg ((x ⬝ᵥ signs s)^2 - 6)]
    next h =>
      linarith only [h, show 0 ≤ (x ⬝ᵥ signs s)^4 by positivity]
  have h := (fair n).mono hb
  rw [History.add, History.add, fair_const, History.scale, History.scale, hi,
    (fair_moments x).1, hx] at h
  have h₄ := (fair_moments x).2
  rw [hx] at h₄
  linarith

def augment (X : Rect m n) (a : ℝ) := join X (a • (1 : Mat n))

def probe (X : Rect m n) (v a : ℝ) (s : Fin (m+n) → Bool) : Vec m :=
  X *ᵥ ((Xᵀ * X + v • (1 : Mat n))⁻¹ *ᵥ ((augment X a)ᵀ *ᵥ signs s))

theorem probe_moments (X : Rect m n) {v a : ℝ} (hv : 0 < v) (ha : a^2 = v) (i : Fin m) :
    (fair (m+n)).avg (fun s => (probe X v a s i)^2) = score X v i ∧
    (fair (m+n)).avg (fun s => (probe X v a s i)^4) ≤ 3 * score X v i ^ 2 := by
  let G := Xᵀ * X + v • (1 : Mat n)
  let x := G⁻¹ *ᵥ X i
  let y := augment X a *ᵥ x
  have hpos : G.PosDef := by
    rw [show G = v • (1 : Mat n) + Xᵀ * X by unfold G; exact add_comm _ _]
    apply (PosDef.one.smul hv).add_posSemidef
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hGt : Gᵀ = G :=
    (Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian).eq
  have hlin (s : Fin (m+n) → Bool) : probe X v a s i = y ⬝ᵥ signs s := by
    change X i ⬝ᵥ (G⁻¹ *ᵥ ((augment X a)ᵀ *ᵥ signs s)) = _
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hGt,
      dotProduct_transpose_mulVec, dotProduct_comm]
  have hx : G *ᵥ x = X i := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hpos.isUnit), one_mulVec]
  have hy : len2 y = score X v i := by
    change len2 (join X (a • (1 : Mat n)) *ᵥ x) = X i ⬝ᵥ x
    rw [join_len, smul_mulVec, one_mulVec, dotProduct_comm (X i), ← hx]
    unfold G
    rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec, dotProduct_smul]
    simp only [len2, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← ha, sq, mul_assoc]
  simp only [hlin, ← hy]
  exact fair_moments y


/-- A block of h independent length-n Rademacher vectors. -/
def draws (h n : ℕ) : History (Fin h → Fin n → Bool) where
  mass _ := (((2 : ℝ)^n)^h)⁻¹
  nn _ := by positivity
  total := by simp

private theorem draws_const (h : ℕ) (a : ℝ) :
    (draws h n).avg (fun _ => a) = a := by
  have h₀ : (draws h n).avg (fun _ => (1:ℝ)) = 1 := by simp [History.avg,draws]
  simpa only [mul_one, h₀] using (draws h n).scale a (fun _ => 1)

private theorem draws_succ {h : ℕ} (f : (Fin (h+1) → Fin n → Bool) → ℝ) :
    (draws (h+1) n).avg f =
    (draws h n).avg fun s => (fair n).avg fun a =>
      f (Fin.cons (α := fun _ => Fin n → Bool) a s) := by
  simp only [History.avg, fair, draws]
  rw [← (Fin.consEquiv (fun _ => Fin n → Bool)).sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  change (((2:ℝ)^n)^(h+1))⁻¹ * f (Fin.cons (α := fun _ => Fin n → Bool) a s) = _
  rw [pow_succ, _root_.mul_inv_rev]
  ring

theorem draws_variance (f : (Fin n → Bool) → ℝ) (hf : (fair n).avg f = 0) (h : ℕ) :
    (draws h n).avg (fun s => (∑ i, f (s i))^2) =
      h * (fair n).avg (fun s => f s ^ 2) := by
  induction h with
  | zero => simp [History.avg]
  | succ h ih =>
    have hs (s : Fin h → Fin n → Bool) :
        (fair n).avg (fun a => (∑ i, f (Fin.cons (α := fun _ => Fin n → Bool) a s i))^2) =
        (fair n).avg (fun a => f a ^ 2) + (∑ i, f (s i))^2 := by
      have he (a : Fin n → Bool) : (∑ i, f (Fin.cons (α := fun _ => Fin n → Bool) a s i))^2 =
          f a ^ 2 + (2*(∑ i, f (s i))) * f a + (∑ i, f (s i))^2 := by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
      simp only [he, History.add, History.scale, hf, mul_zero, add_zero, fair_const]
    rw [draws_succ]
    simp only [hs, History.add, draws_const, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem probe_variance (X : Rect m n) {v a : ℝ} (hv : 0 < v) (ha : a^2 = v)
    (i : Fin m) (h : ℕ) :
    (draws h (m+n)).avg (fun s =>
      (∑ j, ((probe X v a (s j) i)^2 - score X v i))^2) ≤
        h * (2 * score X v i ^ 2) := by
  let f := fun s => (probe X v a s i)^2 - score X v i
  obtain ⟨h₂,h₄⟩ := probe_moments X hv ha i
  have hz : (fair (m+n)).avg f = 0 := by
    unfold f
    simp only [sub_eq_add_neg, History.add, h₂, fair_const, add_neg_cancel]
  have hh := draws_variance f hz h
  refine hh.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg h))
  have he (s : Fin (m+n) → Bool) : f s ^ 2 =
      (probe X v a s i)^4 + (-2 * score X v i) * (probe X v a s i)^2 +
      score X v i ^ 2 := by unfold f; ring
  simp only [he, History.add, History.scale, fair_const, h₂]
  linarith

/-- A 256-probe block misses the quarter-relative-error interval with
probability at most 1/8, conditional on a positive score. -/
theorem block_failure (X : Rect m n) {v a : ℝ} (hv : 0 < v) (ha : a^2 = v)
    (i : Fin m) (hi : 0 < score X v i) :
    (∑ s with (64 * score X v i)^2 <
      (∑ j, ((probe X v a (s j) i)^2 - score X v i))^2, (draws 256 (m+n)).mass s) ≤
      (1:ℝ)/8 := by
  refine ((draws 256 (m+n)).cap (by positivity) (fun s => sq_nonneg _)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine (probe_variance X hv ha i 256).trans ?_
  norm_num
  linarith


/-- Exponential amplification with an explicit product mass. The input
block can be subnormalized. No median data structure is needed to state
the event that at least half the blocks are bad. -/
theorem majority {Ω : Type} [Fintype Ω] (p : History Ω) (bad : Ω → Prop)
    [DecidablePred bad] (hb : (∑ a with bad a, p.mass a) ≤ 1/8) (h : ℕ) :
    (∑ s : Fin h → Ω with h ≤ 2 * (univ.filter (fun i => bad (s i))).card,
      ∏ i, p.mass (s i)) ≤ (11/16)^h := by
  let g := fun a => if bad a then (4:ℝ) else 1
  have he : ∑ a, p.mass a * g a ≤ 11/8 := by
    have hi (a) : p.mass a * g a = p.mass a + 3 * (if bad a then p.mass a else 0) := by
      unfold g
      split <;> ring
    simp only [hi, sum_add_distrib, ← Finset.mul_sum, ← sum_filter]
    linarith only [p.total, hb]
  have hn (a) : 0 ≤ p.mass a * g a := by
    apply mul_nonneg (p.nn _)
    unfold g
    split <;> norm_num
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^h)
  rw [Finset.sum_mul, ← mul_pow, show (11:ℝ)/16 * 2 = 11/8 by norm_num]
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun a _ => hn a) he h)
  have hp : (∑ a, p.mass a * g a)^h =
      ∑ s : Fin h → Ω, ∏ i, (p.mass (s i) * g (s i)) := by
    simpa only [Finset.prod_const, card_fin] using
      Fintype.prod_sum (κ := fun _ : Fin h => Ω) (fun _ a => p.mass a * g a)
  rw [hp]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun s _ _ => prod_nonneg (fun _ _ => hn _)))
  intro s hs
  rw [prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => p.nn _)
  have hsg : (∏ i, g (s i)) = (2:ℝ)^(2 * (univ.filter (fun i => bad (s i))).card) := by
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num, ← Finset.prod_const, prod_filter]
  rw [hsg]
  exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hs).2

/-- Exact independent signs and a positive ridge score. -/
theorem probes_amplified (X : Rect m n) {v a : ℝ} (hv : 0 < v) (ha : a^2 = v)
    (i : Fin m) (hi : 0 < score X v i) (h : ℕ) :
    let bad := fun s : Fin 256 → Fin (m+n) → Bool =>
      (64 * score X v i)^2 < (∑ j, ((probe X v a (s j) i)^2 - score X v i))^2
    (∑ s : Fin h → Fin 256 → Fin (m+n) → Bool
      with h ≤ 2 * (univ.filter (fun j => bad (s j))).card,
      ∏ j, (draws 256 (m+n)).mass (s j)) ≤ (11/16)^h := by
  intro bad
  exact majority _ bad (block_failure X hv ha i hi) h

/-- At zero leverage the ideal probe coordinate is identically zero. -/
theorem probe_zero (X : Rect m n) {v a : ℝ} (hv : 0 < v) (ha : a^2 = v)
    (i : Fin m) (hi : score X v i = 0) (s : Fin (m+n) → Bool) :
    probe X v a s i = 0 := by
  have h := (probe_moments X hv ha i).1.trans hi
  unfold History.avg at h
  have hz := (sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg ((fair (m+n)).nn t)
    (sq_nonneg (probe X v a t i)))).mp h s (mem_univ s)
  have hp : (fair (m+n)).mass s ≠ 0 := by unfold fair; dsimp; positivity
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hp)

end KE01.Stack
