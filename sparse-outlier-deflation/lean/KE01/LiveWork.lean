import KE01.Randomized
import KE01.ScheduleTotal

/-! # Pathwise work for a live prefix of the adaptive experiment

A cap test can reject a sample before a complete ladder exists. At each
stage that is actually used, the realized segment from the current index
to the terminal index has both the integer caps and the concrete work
inequalities. Extending both numerical sequences by zeros at smaller
indices allows the same recurrence estimate to charge that segment.
No success event or spectral accuracy of the sketches is needed. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open Stack Recursive
variable {Ω : Type} {m n : ℕ}

theorem nnz_of_support {A X : Rect m n} (h : ∀ i j, A i j = 0 → X i j = 0) :
    nnz X ≤ nnz A := by
  unfold nnz
  refine sum_le_sum fun i _ => ?_
  unfold rowWidth
  refine card_le_card fun j hj => ?_
  exact mem_filter.mpr ⟨mem_univ _,fun hz => (mem_filter.mp hj).2 (h i j hz)⟩

theorem Rates.tall_nnz (r : Rates m) (X : Rect m n) (z : Bits m) :
    nnz (r.sample X z) ≤ nnz X :=
  nnz_of_support fun i j h => by simp [Rates.sample,diagonal_mul,h]

theorem Rates.short_nnz (r : Rates m) (X : Rect m n) (z : Bits m) :
    nnz (r.S z * X) ≤ nnz X := (r.sample_nnz z X).le.trans (r.tall_nnz X z)

theorem Saved.tall_nnz (R : Saved Ω n) (X : Mat n) (w : Ω) :
    nnz (R.tall X w) ≤ nnz X := (R.r w).tall_nnz X (R.z w)

theorem Saved.short_nnz (R : Saved Ω n) (X : Mat n) (w : Ω) :
    nnz (R.short X w) ≤ nnz X := (R.r w).short_nnz X (R.z w)

theorem packedCore_nnz (R C : Saved Ω n) (X : Mat n) (w : Ω) :
    nnz (packedCore R C X w) ≤ nnz X := by
  unfold packedCore
  rw [← nnz_trans,transpose_mul,transpose_transpose]
  refine ((C.r w).short_nnz (R.short X w)ᵀ (C.z w)).trans ?_
  rw [nnz_trans]
  exact R.short_nnz X w

theorem Layer.core_nnz (U : Layer Ω n) (X : Mat n) (w : Ω) :
    nnz (U.core X w) ≤ nnz X := packedCore_nnz U.row U.col X w

namespace Trial
open Schedule

variable {D : Trial n} {a : Bank n} {i j l : ℕ} {κ η Y : ℝ}

theorem X_nnz (D : Trial n) (i : ℕ) : nnz (D.X i) ≤ nnz D.A := by
  rw [X]
  split
  · exact le_rfl
  · exact nnz_of_support (endpoint_support D.A D.R D.k)

theorem tall_nnz (D : Trial n) (i : ℕ) (R : Saved Ω n) (w : Ω) :
    nnz (R.tall (D.X i) w) ≤ nnz D.A :=
  (R.tall_nnz _ _).trans (D.X_nnz i)

theorem short_nnz (D : Trial n) (i : ℕ) (R : Saved Ω n) (w : Ω) :
    nnz (R.short (D.X i) w) ≤ nnz D.A :=
  (R.short_nnz _ _).trans (D.X_nnz i)

theorem raw_footprint (D : Trial n) (i : ℕ) (R : Saved Ω n) (w : Ω) :
    footprint D.A (R.short (D.X i) w) ≤ 6 * nnz D.A := by
  have hd := D.dim
  have hn := D.hN
  have hs := D.short_nnz i R w
  have hr := select_le (R.z w)
  unfold footprint
  omega

/-- Even a newly generated, hence potentially rejected, pair of sampled
matrices uses at most this many slots before its cap is checked. -/
theorem edge_slots_le (D : Trial n) (i : ℕ) (U V : Layer Ω n) (w : Ω) :
    edgeSlots U V D.A (D.X i) w ≤ 7 * nnz D.A := by
  have hd := D.dim
  have hn := D.hN
  have h₁ := U.core_nnz D.A w
  have h₂ := (packedCore_nnz V.row U.col (D.X i) w).trans (D.X_nnz i)
  have h₃ := select_le (U.row.z w)
  have h₄ := select_le (V.row.z w)
  have h₅ := select_le (U.col.z w)
  unfold edgeSlots
  omega

/-- Numerical extension only, no extra inverse or sketch is constructed. -/
def zeroBefore (i : ℕ) (s : ℕ → ℕ) (r : ℕ) : ℕ := if i ≤ r then s r else 0

theorem Valid.padded_caps (h : D.Valid a i j) (w : a.Ω) (hw : a.clear w) :
    Caps D.B D.R D.T D.L (nnz D.A) D.k (zeroBefore i (a.p.slots w)) := by
  have hc := h.fits w hw
  constructor
  · intro r hr
    rw [zeroBefore]
    split
    next hi => exact hc.1 r hi hr
    next => simp
  · rw [zeroBefore,ite_eq_left h.realized.level]
    exact hc.2

theorem Valid.padded_edges (h : D.Valid a i j) (w : a.Ω) :
    Edges D.B D.R D.T (zeroBefore i (a.p.slots w)) (zeroBefore i (a.times w)) := by
  have he := h.suffix w
  constructor
  · intro r hr
    by_cases hi : i ≤ r
    · simp only [zeroBefore,ite_eq_left hi,ite_eq_left (Nat.le_succ_of_le hi)]
      exact he.step r hi hr
    · rw [zeroBefore,zeroBefore,ite_eq_right hi,ite_eq_right hi,Nat.cast_zero,zero_add]
      positivity
  · simp only [zeroBefore,ite_eq_left h.realized.level]
    exact he.last

/-- Actual cost of the retained compressed inverse and its width.
The hypothesis 'clear' only checks the resource caps already tested. -/
theorem Valid.suffix_work (c : Context D l) (hB : D.B = base 2000000 D.L)
    (h : D.Valid a i j) (w : a.Ω) (hw : a.clear w)
    (hκ : 1 ≤ κ) (hη : 0 < η) (hy : Fits (nnz D.A) D.k κ η Y) :
    κ * (((a.f w).cost:ℝ) + a.p.slots w i) ≤
      coefficient 2000000 (ChainCost.delta η) *
        (D.L:ℝ)^logPower (ChainCost.delta η) * Y := by
  have hc := h.padded_caps w hw
  have he := h.padded_edges w
  have hk : 0 ≤ κ := by linarith
  have hp := mul_nonneg (coefficient_nonneg 2000000 (ChainCost.delta η))
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) D.L) (logPower (ChainCost.delta η)))
  have hC : 2 ≤ 2000000 := by decide
  have eq (s : ℕ → ℕ) : zeroBefore i s i = s i := ite_eq_left le_rfl
  rw [← h.time w,← eq (a.times w),← eq (a.p.slots w)]
  rcases hy with hy|⟨ω,hr,hy⟩
  · refine (scheduled_uniform D.hk D.hkn D.hN hC c.scales.budget D.hn' hk hη
      hB rfl rfl hc he h.realized.level).trans ?_
    exact mul_le_mul_of_nonneg_left hy hp
  · refine (scheduled_regime D.hk D.hkn D.hN hC c.scales.budget D.hn' hk hη hr
      hB rfl rfl hc he h.realized.level).trans ?_
    exact mul_le_mul_of_nonneg_left hy hp

theorem Valid.raw_slots (c : Context D l) (h : D.Valid a i j) (w : a.Ω) :
    ((D.raw a.p i j a.f w).cost:ℝ) ≤ D.B *
      (((a.f w).cost:ℝ) + a.p.slots w i + 6 * nnz D.A) := by
  have hs := (c.stage i j).positive
  have hh := descend_work (q := a.f w)
    (D.raw_footprint i a.p.U.row w) (h.count w) hs le_rfl c.scales.budget c.base
  rw [div_self hs.ne',Real.sqrt_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact (le_add_of_nonneg_right (by positivity)).trans hh

/-- Every intermediate raw application on a live history satisfies the
same weighted bound. Neither the probability law of the history nor its
membership in the success event occurs in the hypotheses. -/
theorem Valid.raw_work (c : Context D l) (hB : D.B = base 2000000 D.L)
    (h : D.Valid a i j) (w : a.Ω) (hw : a.clear w)
    (hκ : 1 ≤ κ) (hη : 0 < η) (hy : Fits (nnz D.A) D.k κ η Y) :
    κ * ((D.raw a.p i j a.f w).cost:ℝ) ≤ 7 * D.B *
      ((coefficient 2000000 (ChainCost.delta η) + 1) *
        (D.L:ℝ)^logPower (ChainCost.delta η) * Y) := by
  let b := coefficient 2000000 (ChainCost.delta η)
  let m := logPower (ChainCost.delta η)
  let H := (b+1)*(D.L:ℝ)^m*Y
  have hb : 0 ≤ b := coefficient_nonneg _ _
  have hk : 0 ≤ κ := by linarith
  have hy₀ := (mul_nonneg (Nat.cast_nonneg _) hk).trans (hy.sparse hκ)
  have hl : (1:ℝ) ≤ D.L := by exact_mod_cast c.scales.budget
  have hn : (nnz D.A:ℝ)*κ ≤ H := (hy.sparse hκ).trans
    (le_mul_of_one_le_left hy₀ (one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_pow₀ hl)))
  have hh : κ * (((a.f w).cost:ℝ) + a.p.slots w i) ≤ H :=
    (h.suffix_work c hB w hw hκ hη hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hy₀)
  refine (mul_le_mul_of_nonneg_left (h.raw_slots c w) hk).trans ?_
  change _ ≤ 7 * D.B * H
  rw [mul_left_comm,show 7 * (D.B:ℝ) * H = D.B * (7 * H) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hn,hh]

end Trial
end KE01.TracePower
