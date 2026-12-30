import KE01.StackCount
import KE01.StackLeverage

/-! # Sampling and entry counts for two adjacent ridge systems

Row and column choices are stored as Boolean coordinate masks. A diagonal
multiplier encodes both zero and the inverse-square-root inclusion weight.
We permit padding with zero rows for the spectral argument. The support
count charges only the retained input coordinates. -/

noncomputable section
open Matrix Finset
namespace KE01.Stack

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
variable {n m r : ℕ}

/-- Vertical concatenation. -/
def join (X : Rect m n) (Y : Rect r n) : Rect (m+r) n :=
  Matrix.of fun i => Fin.addCases (motive := fun _ => Vec n) (fun j => X j) (fun j => Y j) i

theorem join_left (X : Rect m n) (Y : Rect r n) (i : Fin m) :
    join X Y (Fin.castAdd r i) = X i := by funext j; simp [join]

theorem join_right (X : Rect m n) (Y : Rect r n) (i : Fin r) :
    join X Y (Fin.natAdd m i) = Y i := by funext j; simp [join]

theorem join_len (X : Rect m n) (Y : Rect r n) (x : Vec n) :
    len2 (join X Y *ᵥ x) = len2 (X *ᵥ x) + len2 (Y *ᵥ x) := by
  rw [len2_sum, Fin.sum_univ_add, len2_sum, len2_sum]
  simp only [mulVec, join_left, join_right]

theorem join_add (X E : Rect m n) (Y H : Rect r n) :
    join (X + E) (Y + H) = join X Y + join E H := by
  ext i j
  cases i using Fin.addCases <;> simp [join_left, join_right]

theorem join_mul (X : Rect m n) (Y : Rect r n) (P : Mat n) :
    (join X Y) * P = join (X * P) (Y * P) := by
  ext i j
  cases i using Fin.addCases <;> simp only [Matrix.mul_apply, join_left, join_right]

def paired (X Y : Mat n) (w z : Vec n) :=
  join (diagonal w * X) (diagonal z * Y)

theorem paired_add (X E Y H : Mat n) (w z : Vec n) :
    paired (X+E) (Y+H) w z = paired X Y w z + paired E H w z := by
  simp only [paired, Matrix.mul_add, join_add]

theorem paired_projection {L K P : Mat n} (hP : Projector P)
    (hL : P * Lᵀ = Lᵀ) (hK : P * Kᵀ = Kᵀ) (w z : Vec n) :
    P * (paired L K w z)ᵀ = (paired L K w z)ᵀ := by
  have h₁ : L * P = L := by
    simpa only [transpose_mul, transpose_transpose, hP.symm] using congrArg Matrix.transpose hL
  have h₂ : K * P = K := by
    simpa only [transpose_mul, transpose_transpose, hP.symm] using congrArg Matrix.transpose hK
  have h : paired L K w z * P = paired L K w z := by
    rw [paired, join_mul, Matrix.mul_assoc, Matrix.mul_assoc, h₁, h₂]
  simpa only [transpose_mul, hP.symm] using congrArg Matrix.transpose h

theorem paired_tail (p : History Ω) {w z : Ω → Vec n}
    (hw : ∀ i, p.avg (fun a => (w a i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun a => (z a i)^2) ≤ 1)
    {E H : Mat n} {b : ℝ} (x : Vec n)
    (he : len2 (E *ᵥ x) ≤ b) (hh : len2 (H *ᵥ x) ≤ b) :
    p.avg (fun a => len2 (paired E H (w a) (z a) *ᵥ x)) ≤ 2*b := by
  have h (a : Ω) : len2 (paired E H (w a) (z a) *ᵥ x) =
      (∑ i, (E *ᵥ x) i ^ 2 * w a i ^ 2) + ∑ i, (H *ᵥ x) i ^ 2 * z a i ^ 2 := by
    rw [paired, join_len, ← mulVec_mulVec, ← mulVec_mulVec, len2_sum, len2_sum]
    simp only [mulVec_diagonal, mul_pow, mul_comm]
  simp only [h]
  rw [History.add, two_mul]
  exact add_le_add ((p.sampled_column (w := fun a i => w a i ^ 2) hw _).trans he)
    ((p.sampled_column (w := fun a i => z a i ^ 2) hz _).trans hh)


/-- Expected surviving support for either component of a paired sketch.
The hypotheses specify upper bounds for the row marginal and the conditional
column marginal in terms of actual ridge scores. They do not require
independence of the column probabilities from the sampled rows. Here b
bounds the squared spectral norm of either remainder. -/
theorem paired_support (s : Finset (Fin n × Fin n)) (p : History Ω) (q : Ω → History Λ)
    (r : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool)
    {X Y R L K E H : Mat n} {k : ℕ}
    (hX : X = L + E) (hY : Y = K + H) (hR : R = X ∨ R = Y)
    (hk : L.rank + K.rank ≤ 3*k)
    {b : ℝ} (hb : 0 ≤ b)
    (hE : ∀ x, len2 (E *ᵥ x) ≤ b * len2 x)
    (hH : ∀ x, len2 (H *ᵥ x) ≤ b * len2 x)
    (hEt : ∀ x, len2 (Eᵀ *ᵥ x) ≤ b * len2 x)
    (hHt : ∀ x, len2 (Hᵀ *ᵥ x) ≤ b * len2 x)
    {w z : Ω → Vec n} (hw : ∀ i, p.avg (fun a => (w a i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun a => (z a i)^2) ≤ 1)
    {u v a f g j : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ g) (hj : 0 ≤ j)
    (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ a * score R v i + f)
    (hc : ∀ h i, (q h).avg (fun t => bit (c h t i)) ≤
      g * score (paired X Y (w h) (z h))ᵀ u i + j) :
    p.avg (fun h => (q h).avg fun t => (kept s (r h) (c h t) : ℝ)) ≤
      9*a*g*(k:ℝ)^2 + ((a*(b/v)+f)*g + (g*(2*b/u)+j))*s.card := by
  obtain ⟨P,hP,hPL,hPK,hpm⟩ := joint_range L K
  obtain ⟨Q,hQ,hQL,hQK,hqm⟩ := joint_range Lᵀ Kᵀ
  rw [rank_transpose, rank_transpose] at hqm
  have hmass : (L.rank:ℝ) + K.rank ≤ 3*(k:ℝ) := by exact_mod_cast hk
  let x := fun i : Fin n => (Pi.single i 1 : Vec n) - Q *ᵥ Pi.single i 1
  let d := fun h i => g*(len2 (paired E H (w h) (z h) *ᵥ x i)/u)+j
  refine support_bound s p q r c (μ := fun i => P i i) (ν := fun i => Q i i)
    (fun i => (hP.range_diag i).1) (fun i => (hQ.range_diag i).1)
    (fun i => (hQ.range_diag i).2) (hpm.trans hmass) (hqm.trans hmass)
    ha (by positivity) hg d ?_ ?_ ?_ ?_
  · intro h i
    unfold d
    have := len2_nonneg (paired E H (w h) (z h) *ᵥ x i)
    positivity
  · intro i
    have hs : score R v i ≤ P i i + b/v := by
      rcases hR with h|h
      · rw [h]
        exact score_row_bound hv hP hPL hX hb hEt i
      · rw [h]
        exact score_row_bound hv hP hPK hY hb hHt i
    exact (hr i).trans (by linarith only [mul_le_mul_of_nonneg_left hs ha])
  · intro h i
    have hD : (paired X Y (w h) (z h))ᵀ =
        (paired L K (w h) (z h))ᵀ + (paired E H (w h) (z h))ᵀ := by
      rw [hX, hY, paired_add, transpose_add]
    have hs := score_projection hu hQ (paired_projection hQ hQL hQK _ _) hD i
    rw [transpose_transpose] at hs
    refine (hc h i).trans ?_
    unfold d x
    linarith only [mul_le_mul_of_nonneg_left hs hg]
  · intro i
    have hxi : len2 (x i) ≤ 1 := by
      refine (hQ.complement _).trans ?_
      simp [len2, dotProduct, Pi.single_apply]
    have hp := paired_tail p hw hz (x i)
      ((hE _).trans (mul_le_of_le_one_right hb hxi))
      ((hH _).trans (mul_le_of_le_one_right hb hxi))
    unfold d
    rw [History.add, History.scale]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hg) (p.const hj)
    apply le_trans _ (div_le_div_of_nonneg_right hp hu.le)
    simp only [History.avg, ← mul_div_assoc, Finset.sum_div, le_refl]


def selected (r : Fin n → Bool) : ℕ := (univ.filter fun i => r i).card

theorem selected_eq (r : Fin n → Bool) :
    (selected r : ℝ) = ∑ i, bit (r i) := by
  rw [selected, ← Finset.sum_boole]
  rfl

/-- Expected row count at an endpoint with a low-rank plus small
Frobenius error witness. -/
theorem row_count (p : History Ω) (r : Ω → Fin n → Bool)
    {X L E : Rect n m} (hX : X = L + E) {v a f : ℝ} (hv : 0 < v) (ha : 0 ≤ a)
    (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ a * score X v i + f) :
    p.avg (fun h => (selected (r h) : ℝ)) ≤ a * (L.rank + frob2 E / v) + n*f := by
  simp only [selected_eq, History.exchange]
  refine (sum_le_sum fun i _ => hr i).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_fin, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (score_mass hv hX) ha) le_rfl

/-- The sampled residual has no greater Frobenius energy in expectation. -/
theorem row_energy (p : History Ω) {w : Ω → Vec n}
    (hw : ∀ i, p.avg (fun a => (w a i)^2) ≤ 1) (E : Mat n) :
    p.avg (fun h => frob2 (diagonal (w h) * E)) ≤ frob2 E := by
  simp only [frob2, History.exchange]
  refine sum_le_sum fun i _ => ?_
  simp only [len2_sum, diagonal_mul, mul_pow, History.exchange]
  refine sum_le_sum fun j _ => ?_
  have hh (a : Ω) : w a i ^ 2 * E i j ^ 2 = E i j ^ 2 * w a i ^ 2 := mul_comm _ _
  simp only [hh, History.scale]
  exact mul_le_of_le_one_right (sq_nonneg _) (hw i)

/-- Endpoint column count, conditional on the sampled rows, then
averaged over the preceding histories without renormalizing. -/
theorem column_count (p : History Ω) (q : Ω → History Λ) (c : Ω → Λ → Fin n → Bool)
    {X L E : Mat n} (hX : X = L + E) {v a f : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (hf : 0 ≤ f)
    {w : Ω → Vec n} (hw : ∀ i, p.avg (fun s => (w s i)^2) ≤ 1)
    (hc : ∀ s i, (q s).avg (fun t => bit (c s t i)) ≤
      a * score (diagonal (w s) * X)ᵀ v i + f) :
    p.avg (fun s => (q s).avg (fun t => (selected (c s t) : ℝ))) ≤
      a * (L.rank + frob2 E / v) + n*f := by
  have hbound (s : Ω) : (q s).avg (fun t => (selected (c s t) : ℝ)) ≤
      a * (L.rank + frob2 (diagonal (w s) * E) / v) + n*f := by
    have hd : (diagonal (w s) * X)ᵀ = (diagonal (w s) * L)ᵀ + (diagonal (w s) * E)ᵀ :=
      by rw [hX, Matrix.mul_add, transpose_add]
    refine (row_count (q s) (c s) hd hv ha (hc s)).trans ?_
    rw [rank_transpose, frob2_transpose]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr (rank_mul_le_right _ _)) le_rfl) ha) le_rfl
  refine (p.mono hbound).trans ?_
  rw [History.add, History.scale, History.add]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (p.const (by positivity)) ?_) ha) (p.const (by positivity))
  refine le_trans ?_ (div_le_div_of_nonneg_right (row_energy p hw E) hv.le)
  simp only [History.avg, ← mul_div_assoc, Finset.sum_div, le_refl]

end KE01.Stack
