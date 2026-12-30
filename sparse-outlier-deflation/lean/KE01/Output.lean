import KE01.Ladder
import KE01.ScheduleTrial

/-! The last two refinements, physical residual and one-trial guarantee. -/
noncomputable section
open Matrix Finset
namespace KE01.Recursive
open Switch Power
variable {n B R T L j : ℕ} {κ ε s : ℝ} {A D : Mat n}

def ratio (κ : ℝ) := 1 + 16*κ^2

theorem ratio_one (κ : ℝ) : 1 ≤ ratio κ := by unfold ratio; nlinarith [sq_nonneg κ]

theorem high_relax {G Q : Mat n} (hg : G.PosDef) (hL : 1 ≤ L)
    (hq : Accurate G Q (theta L)) : Accurate G Q (1/4) := by
  refine relax hg hq (one_div_le_one_div_of_le (by norm_num) ?_)
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))

def baseShift (s κ : ℝ) := 16 * κ^2 * s

theorem le_baseShift (hs : 0 < s) (hk : 1 ≤ κ) : s ≤ baseShift s κ := by
  unfold baseShift
  exact le_mul_of_one_le_left hs.le (by nlinarith)

theorem test_pair (A : Mat n) (hs : 0 < s) (hk : 1 ≤ κ) :
    Pair (primal A s) (primal A (baseShift s κ)) (ratio κ) := by
  intro x
  rw [primal_form, primal_form]
  have hu := mul_le_mul_of_nonneg_right (le_baseShift hs hk) (len2_nonneg x)
  have ha := len2_nonneg (A *ᵥ x)
  have hb := mul_nonneg hs.le (len2_nonneg x)
  have hc := mul_nonneg (sq_nonneg κ) ha
  have hd := mul_nonneg (sq_nonneg κ) hb
  unfold Stack.ridge ratio
  unfold baseShift at *
  constructor <;> linarith

theorem solve_pair (A : Mat n) (hs : 0 < s) (ha : s ≤ sv A (n-1)^2) (κ : ℝ) :
    Pair (primal A 0) (primal A (baseShift s κ)) (ratio κ) := by
  intro x
  rw [primal_form, primal_eq]
  have h := final_sandwich hs ha κ x
  unfold Stack.ridge ratio baseShift
  dsimp only at h
  have hn := len2_nonneg (A *ᵥ x)
  constructor <;> linarith [mul_nonneg (sq_nonneg κ) hn]

def last (A : Mat n) (q : Code n) (v κ : ℝ) (L : ℕ) :=
  improve (gram A v) q (ratio κ) L

theorem last_valid (A : Mat n) {q : Code n} (h : q.Valid) (v κ : ℝ) (L : ℕ) :
    (last A q v κ L).Valid := improve_valid (ratio_one κ) (gram_valid _ _) h L

theorem test_correct {q : Code n} (hs : 0 < s) (hk : 1 ≤ κ) (hL : 1 ≤ L)
    (hq : Accurate (primal A (baseShift s κ)) q.mat (theta L)) :
    Accurate (KE01.ridge A s) (last A q s κ L).mat (theta L) := by
  have hp := primal_pos A (hs.trans_le (le_baseShift hs hk))
  rw [← primal_eq]
  exact improve_accurate (G := gram A s) (primal_pos _ hs) hp (ratio_one _) hL
    (high_relax hp hL hq) (test_pair A hs hk)

def answer (A : Mat n) (q : Code n) (κ : ℝ) (L : ℕ) (b : Vec n) : Work (Vec n) :=
  let c := mv Aᵀ b
  let x := (last A q 0 κ L).eval c.val
  ⟨x.val, c.ops + x.ops⟩


theorem answer_correct {q : Code n} (hA : IsUnit A.det)
    (hs : 0 < s) (hk : 1 ≤ κ) (hL : 1 ≤ L) (he : theta L ≤ ε)
    (ha : s ≤ sv A (n-1)^2) (hv : q.Valid)
    (hq : Accurate (primal A (baseShift s κ)) q.mat (theta L)) (b : Vec n) :
    len2 (A *ᵥ (answer A q κ L b).val - b) ≤ ε^2 * len2 b := by
  have hp := primal_pos A (hs.trans_le (le_baseShift hs hk))
  have hg : (primal A 0).PosDef := by
    simpa only [primal, zero_smul, add_zero, conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hA))
  have hz : Accurate (primal A 0) (last A q 0 κ L).mat (theta L) :=
    improve_accurate (G := gram A 0) hg hp (ratio_one _) hL (high_relax hp hL hq)
      (solve_pair A hs ha κ)
  rw [show primal A 0 = Aᵀ * A by simp [primal]] at hz
  dsimp only [answer]
  rw [mv_val, (last_valid A hv 0 κ L).1]
  exact final_residual hA (by unfold theta; positivity) he hz b

theorem last_cost (A : Mat n) (q : Code n) (v : ℝ) (hL : 1 ≤ L) (hk : 1 ≤ κ) :
    ((last A q v κ L).cost:ℝ) ≤ 550000 * L * κ *
      (4*nnz A + (q.cost:ℝ) + 18*n + 32) := by
  have h := degree_estimate hL (ratio_one κ)
  have he : Real.sqrt (ratio κ) ≤ 5*κ := by
    rw [Real.sqrt_le_iff]
    unfold ratio
    constructor <;> nlinarith
  unfold last improve gram
  dsimp only
  push_cast
  rw [show (4:ℝ)*nnz A + 2*n + q.cost + 16*n + 32 =
    4*nnz A + (q.cost:ℝ) + 18*n + 32 by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) L)]


abbrev Trials (L n : ℕ) := Fin (1000*L) → Fin n → Bool

def continueTrial (A : Mat n) (q : Code n) (s κ : ℝ) (L : ℕ) (z : Trials L n) : Prop :=
  Advance A (s • (last A q s κ L).mat) s L z

open scoped Classical

/-- A passing probe gives a legitimate next scale. On the event of no
passing probe the computed answer passes the physical residual test except
with the stated small mass, for fixed good ridge samples. -/
theorem trial_result {p : Ladder n} (hA : IsUnit A.det)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hk : 1 ≤ κ) (hj : Reached A j)
    (hL : L = budget n j ε) (hn : 0 < n) (he : 0 < ε) (he' : ε < 1/2)
    (hp : p.Good A D B R T (baseShift (scale n j) κ)) (b : Vec n) :
    let s := scale n j
    let q := p.raw A B R T L (baseShift s κ) 0
    let y := answer A q κ L b
    (∀ z, continueTrial A q s κ L z → Reached A (j+1)) ∧
    (∑ z : Trials L n with ¬continueTrial A q s κ L z ∧
        ε^2 * len2 b < len2 (A *ᵥ y.val - b), (Stack.draws (1000*L) n).mass z) ≤
      1 / (10^8 * (L:ℝ)^6) := by
  intro s q y
  have hs : 0 < s := scale_pos hn j
  obtain ⟨hl,hd,ht,-⟩ := budget_spec hn j he he'
  rw [← hL] at hl hd ht
  have hw : j ≤ L := by rw [hL]; unfold budget; omega
  have hscale : Scale n L j (baseShift s κ) := ⟨hn,hl,hw,hd,le_baseShift hs hk⟩
  have hq : Accurate (primal A (baseShift s κ)) q.mat (theta L) := by
    have h := hp.raw_correct hB hR hscale 0 (Nat.zero_le _)
    rw [show shift B R (baseShift (scale n j) κ) 0 = baseShift s κ by
      simp [shift, Schedule.rhoN_start B hR, s]] at h
    exact h
  have hv : q.Valid := p.raw_valid hB hR hscale.positive _ _ _
  refine ⟨fun _ h => reached_succ hj h, ?_⟩
  by_cases ha : s ≤ sv A (n-1)^2
  · have ht' : len2 (A *ᵥ y.val - b) ≤ ε^2 * len2 b :=
      answer_correct hA hs hk hl ht ha hv hq b
    simp [not_lt.mpr ht']
  · refine le_trans ?_ (trial_failure hn hs (le_of_not_ge ha) hl hd (test_correct hs hk hl hq))
    exact sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩)
      (fun z _ _ => (Stack.draws (1000*L) n).nn z)

end KE01.Recursive
