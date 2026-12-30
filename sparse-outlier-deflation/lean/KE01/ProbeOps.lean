import KE01.Output
import KE01.ChainTrace

/-! The raw preconditioner for the next shift supplies the actual probe
inverse for any newly sampled stack, with empty rows left as zero. -/
noncomputable section
open Matrix Finset
namespace KE01.Recursive
open Switch Power TracePower Stack
variable {m n r L j : ℕ} {u v g : ℝ} {A Y : Mat n}

theorem positive_estimate (X : Stack.Rect m n) (Q : Mat n) (a : ℝ) (i : Fin m)
    (s : Probes L (m+n)) : 0 ≤ Stack.estimate X Q a i s := by
  let f := fun t => (∑ j, (Stack.approxProbe X Q a (s t j) i)^2)/256
  have hh : Stack.IsMedian f (Stack.middle f) := Classical.choose_spec _
  have he := hh.1
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (univ.filter (fun t => f t ≤ Stack.middle f)).card
    by omega)
  exact (show 0 ≤ f t by unfold f; positivity).trans (mem_filter.mp ht).2

def floorOK (r : Rates n) := ∀ i, Trial.tiny n ≤ r.p i

theorem probe_floor (X : Stack.Rect n m) (Q : Mat m) (a : ℝ) (hg : 1 ≤ g)
    (hn : 1 ≤ n) (hL : n ≤ 2^L) (s : Probes L (n+m)) :
    floorOK (probeRates X Q a g (Trial.tiny n) L (5*L) s) := by
  intro i
  have hf := rounding_floor hn hL
  have hp := positive_estimate X Q a i s
  have h : Trial.tiny n ≤ 2*(1000*L)*g*Stack.estimate X Q a i s + Trial.tiny n :=
    le_add_of_nonneg_left (by positivity)
  exact (le_min hf.2 h).trans (rounded_window _ _ (hf.1.trans h)).1

theorem select_le (z : Bits n) : selected z ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

def Limited (X : Stack.Rect m n) := ∀ i j, |X i j| ≤ 1

theorem clip {r : Rates n} (h : floorOK r) (z : Bits n) (i : Fin n) :
    |Real.sqrt (r.wt z i)| ≤ (n:ℝ)^5 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  apply weight_le hn (h i)
  unfold Rates.wt
  split
  · exact Or.inr (Real.sq_sqrt (inv_nonneg.mpr (r.pos i).le))
  · exact Or.inl Real.sqrt_zero

theorem padded_bound {r : Rates n} (h : floorOK r) (z : Bits n) (ha : Limited A) (i j) :
    |r.sample A z i j| ≤ (n:ℝ)^5 := by
  change |(r.D z * A) i j| ≤ _
  simp only [Rates.D, diagonal_mul, abs_mul]
  exact (mul_le_mul (clip h z i) (ha i j) (abs_nonneg _) (by positivity)).trans_eq
    (mul_one _)

theorem packed_apply (r : Rates n) (z : Bits n) (X : Stack.Rect n m)
    (i : Fin (selected z)) (j : Fin m) :
    (r.S z * X) i j =
      let a := (keptRows z).orderEmbOfFin rfl i
      Real.sqrt (r.wt z a) * X a j := by
  change (r.D z * X) ((keptRows z).orderEmbOfFin rfl i) j = _
  simp only [Rates.D, diagonal_mul]


theorem row_size {r : Rates n} (h : floorOK r) (z : Bits n) (ha : Limited A) :
    SizeBound (r.S z * A) n := by
  refine ⟨by have := select_le z; omega, by omega, fun i j => ?_⟩
  rw [packed_apply]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.one_le_of_lt j.isLt)
  simpa only [mul_one] using entry_le (ha ((keptRows z).orderEmbOfFin rfl i) j)
    (clip h z _) (show |(1:ℝ)| ≤ (n:ℝ)^5 by rw [abs_one]; exact one_le_pow₀ hn)

theorem core_size {r c : Rates n} (h : floorOK r) (hc : floorOK c)
    (z w : Bits n) (ha : Limited A) : SizeBound (r.S z * A * (c.S w)ᵀ) n := by
  refine ⟨by have := select_le z; omega, by have := select_le w; omega, fun i j => ?_⟩
  have eq := packed_apply c w (r.S z * A)ᵀ j i
  change |(r.S z * A * (c.S w)ᵀ)ᵀ j i| ≤ _
  rw [transpose_mul, transpose_transpose, eq]
  simp only [transpose_apply, packed_apply]
  rw [mul_comm]
  exact entry_le (ha _ _) (clip h z _) (clip hc w _)

theorem tall_size {r : Rates n} (h : floorOK r) (z : Bits n) (ha : Limited A) :
    SizeBound (r.sample A z) n := by
  refine ⟨by omega, by omega, fun i j => (padded_bound h z ha i j).trans ?_⟩
  exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_of_lt i.isLt) (by decide)

theorem join_size {M N : Mat n} (h : SizeBound M n) (k : SizeBound N n) :
    SizeBound (Stack.join M N) n := by
  refine ⟨by omega, by omega, fun i j => ?_⟩
  refine Fin.addCases (fun x => ?_) (fun y => ?_) i
  · rw [Stack.join_left]; exact h.2.2 _ _
  · rw [Stack.join_right]; exact k.2.2 _ _

theorem pair_primal {X : Rect m n} (hu : 0 < u)
    (h : Stack.Approx A X u) : Pair (primal X u) (primal A u) 1 := by
  apply pair_of_ridge hu
  intro x
  have hx := h x
  have ha : 0 ≤ Stack.ridge A u x := add_nonneg (len2_nonneg _)
    (mul_nonneg hu.le (len2_nonneg _))
  constructor <;> linarith

theorem pair_stack {X Y : Mat n} {Z : Mat n} (hu : 0 < u)
    (hd : ∀ x, len2 ((A-Z) *ᵥ x) ≤ 2*u*len2 x)
    (h : Stack.Approx A X u) (k : Stack.Approx Z Y u) :
    Pair (primal (Stack.join X Y) u) (primal A u) 1 := by
  apply pair_of_ridge hu
  intro x
  have hx := h x
  have hy := k x
  have hm := Stack.mask_compare hd x
  unfold Stack.ridge at *
  rw [Stack.join_len]
  constructor <;> linarith [len2_nonneg (A *ᵥ x),len2_nonneg (Y *ᵥ x),
    mul_nonneg hu.le (len2_nonneg x)]


def columnOp (X : Rect m n) (v : ℝ) (L : ℕ) (q : Code n) : Code m :=
  let y := improve (gram X v) q 1 L
  improve (gram Xᵀ v) (side X v y) 1 L

theorem columnOp_valid (X : Rect m n) (hv : 0 < v) (L : ℕ) {q : Code n} (h : q.Valid) :
    (columnOp X v L q).Valid :=
  improve_valid le_rfl (gram_valid _ _)
    (side_valid _ hv (improve_valid le_rfl (gram_valid _ _) h _)) L

theorem pair_refl {H : Mat n} (h : H.PosDef) : Pair H H 1 := by
  intro x
  have h₁ : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by simpa using h.posSemidef.dotProduct_mulVec_nonneg x
  constructor <;> linarith

theorem columnOp_correct {X : Rect m n} {q : Code n} (hs : Scale n L j v)
    (hx : SizeBound X n) (hq : Accurate (primal A v) q.mat (theta L))
    (hp : Pair (primal X v) (primal A v) 1) :
    Accuracy Xᵀ (columnOp X v L q).mat v (theta L) := by
  have hv := hs.positive
  have h₁ := primal_pos A hv
  have h₂ := primal_pos X hv
  have h₃ := dual_pos X hv
  have hy := improve_accurate (G := gram X v) h₂ h₁ le_rfl hs.budget
    (high_relax h₁ hs.budget hq) hp
  have hz := side_accurate (J := X) hs hx hy
  have he : (gram Xᵀ v).mat = dual X v := primal_transpose X v
  exact improve_accurate (G := gram Xᵀ v) (he.symm ▸ h₃) h₃ le_rfl hs.budget hz
    (he.symm ▸ pair_refl h₃)


theorem pair_mask (hu : 0 < u) (hd : ∀ x, len2 ((A-Y) *ᵥ x) ≤ 2*u*len2 x) :
    Pair (primal Y u) (primal A u) 1 := by
  apply pair_of_ridge hu
  intro x
  have hx := Stack.mask_compare hd x
  unfold Stack.ridge at *
  constructor <;> linarith [len2_nonneg (A *ᵥ x),len2_nonneg (Y *ᵥ x),
    mul_nonneg hu.le (len2_nonneg x)]

def scalar (n : ℕ) (v : ℝ) : Code n :=
  ⟨v⁻¹ • (1 : Mat n), fun x => ⟨v⁻¹ • x, n+1⟩, n+1⟩

theorem scalar_valid (v : ℝ) : (scalar n v).Valid :=
  ⟨by intro; simp [scalar, smul_mulVec], fun _ => le_rfl⟩

def start (A : Mat n) (v : ℝ) (L : ℕ) := improve (gram A v) (scalar n v) 1 L

theorem start_valid (A : Mat n) (v : ℝ) (L : ℕ) : (start A v L).Valid :=
  improve_valid le_rfl (gram_valid _ _) (scalar_valid _) L

theorem start_correct (ha : Normalized A) (hv : 0 < v) (hL : 1 ≤ L) (hi : (n:ℝ)^2 ≤ v) :
    Accurate (primal A v) (start A v L).mat (theta L) := by
  have hh : (v • (1 : Mat n)).PosDef := PosDef.one.smul hv
  refine improve_accurate (G := gram A v) (Q := scalar n v) (primal_pos _ hv) hh
    le_rfl hL ?_ ?_
  · have he : (scalar n v).mat = (v • (1 : Mat n))⁻¹ := by
      symm
      apply Matrix.inv_eq_left_inv
      simp [scalar, smul_smul, hv.ne']
    rw [he]
    refine ⟨(isHermitian_iff_isSymm.mp hh.inv.isHermitian).eq, ?_⟩
    intro x
    rw [sub_self, zero_mulVec, dotProduct_zero, abs_zero]
    exact mul_nonneg (by norm_num) (by simpa using hh.inv.posSemidef.dotProduct_mulVec_nonneg x)
  · intro x
    change _ ⬝ᵥ (primal A v *ᵥ _) ≤ _ ∧ _
    dsimp only [gram]
    rw [primal_form, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hb := (max_bound A x).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (sv_nn _ _) (normalized_bounds ha).2 2).trans hi) (len2_nonneg x))
    have hnn := len2_nonneg (A *ᵥ x)
    unfold Stack.ridge len2 at *
    constructor <;> linarith

end KE01.Recursive
