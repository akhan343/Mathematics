import KE01.Recursive
import KE01.ScheduleCost

/-! Construction from a sequence of actual row and common column samples.
The accuracy assumptions are ridge comparisons, not assumptions that any
recursive inverse is correct. The cost recurrence holds even if they fail. -/
noncomputable section
open Matrix Finset
namespace KE01.Recursive
open Switch Power Schedule
variable {n L T B R j : ℕ} {u : ℝ}

structure Ladder (n : ℕ) where
  rows : ℕ → ℕ
  cols : ℕ → ℕ
  P : (i : ℕ) → Stack.Rect (rows i) n
  S : (i : ℕ) → Stack.Rect (cols i) n

def shift (B R : ℕ) (u : ℝ) (i : ℕ) : ℝ := u * rhoN B R i

theorem shift_mono (hB : 1 ≤ B) (hu : 0 < u) (R : ℕ) : Monotone (shift B R u) := by
  intro i k h
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rhoN_mono hB R h)) hu.le

theorem shift_min (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : 0 < u) (i : ℕ) :
    u ≤ shift B R u i := by
  simpa [shift, rhoN_start _ hR] using shift_mono hB hu R (Nat.zero_le i)

namespace Ladder
variable (p : Ladder n)

def C (i : ℕ) := p.P i * (p.S i)ᵀ
def F (i : ℕ) := p.P (i+1) * (p.S i)ᵀ

def width (T i : ℕ) :=
  if i < T then footprint (p.C i) (p.F i)
  else 1 + p.rows i + p.cols i + nnz (p.C i) + p.cols i ^ 2

theorem width_ge (T i : ℕ) : nnz (p.C i) ≤ p.width T i := by
  unfold width footprint
  split <;> omega

def program (B R T L : ℕ) (u : ℝ) (i : ℕ) : Code (p.cols i) :=
  if _h : i < T then
    descend (p.C i) (p.F i) (p.C (i+1)) (shift B R u i) (shift B R u (i+1)) L
      (program B R T L u (i+1))
  else exact (p.C i) (shift B R u i)
termination_by T-i

def time (B R T L : ℕ) (u : ℝ) (i : ℕ) := (p.program B R T L u i).cost

theorem valid (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : 0 < u) (T L i : ℕ) :
    (p.program B R T L u i).Valid := by
  rw [program]
  split
  next hi =>
    exact descend_valid _ _ _ (hu.trans_le (shift_min hB hR hu i))
      (shift_mono hB hu R (by omega)) _ (valid hB hR hu T L (i+1))
  next => exact terminal_valid _
termination_by T-i

theorem edges (hB : 1 < B) (hR : 1 ≤ R) (hu : 0 < u)
    (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) (T : ℕ) :
    Edges B R T (p.width T) (p.time B R T L u) := by
  constructor
  · intro i hi
    unfold time
    rw [program, dite_eq_left hi]
    have hw : footprint (p.C i) (p.F i) ≤ p.width T i := by simp [width, hi]
    have he := descend_work (q := p.program B R T L u (i+1)) hw (p.width_ge T (i+1))
      (hu.trans_le (shift_min hB.le hR hu i)) (shift_mono hB.le hu R (Nat.le_succ i)) hL hb
    have heq : shift B R u (i+1) / shift B R u i =
        (rhoN B R (i+1):ℝ) / rhoN B R i := mul_div_mul_left _ _ hu.ne'
    rw [heq] at he
    exact he
  · unfold time
    rw [program]
    simp only [lt_self_iff_false, ↓reduceDIte, exact, terminal, width, ↓reduceIte]
    exact Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)

structure Good (A D : Mat n) (B R T : ℕ) (u : ℝ) : Prop where
  first : ∀ i < T, Stack.Approx A (p.P i) (shift B R u i)
  last : Stack.Approx D (p.P T) (shift B R u T)
  last_error : ∀ x, len2 ((A-D) *ᵥ x) ≤ 2 * shift B R u T * len2 x
  joint : ∀ i < T, Stack.Joint (p.P i) (p.P (i+1)) (p.S i) (shift B R u i)
  finalCol : Stack.Approx (p.P T)ᵀ (p.C T)ᵀ (shift B R u T)
  cSize : ∀ i ≤ T, SizeBound (p.C i) n
  fSize : ∀ i < T, SizeBound (p.F i) n
  pSize : ∀ i ≤ T, SizeBound (p.P i) n


variable {p} {A D : Mat n}

theorem Good.column (h : p.Good A D B R T u) {i : ℕ} (hi : i ≤ T) :
    Stack.Approx (p.P i)ᵀ (p.C i)ᵀ (shift B R u i) := by
  rcases hi.eq_or_lt with rfl | hi
  · exact h.finalCol
  · exact (h.joint i hi).block

theorem Good.matched (h : p.Good A D B R T u) (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : 0 < u)
    {i : ℕ} (hi : i < T) :
    Match (p.C i) (p.F i) (p.C (i+1)) (shift B R u i) (shift B R u (i+1)) := by
  have hp := hu.trans_le (shift_min hB hR hu i)
  have hv := shift_mono hB hu R (Nat.le_succ i)
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with hj | hj
  · subst T
    exact edge_match hp hv h.last_error (h.first i hi) h.last (h.joint i hi) h.finalCol
  · refine edge_match hp hv ?_ (h.first i hi) (h.first (i+1) hj)
      (h.joint i hi) (h.column hj.le)
    intro x
    rw [sub_self, zero_mulVec, len2, zero_dotProduct]
    exact mul_nonneg (mul_nonneg (by norm_num) (hp.trans_le hv).le) (len2_nonneg _)

theorem Good.correct (h : p.Good A D B R T u) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hs : Scale n L j u) (i : ℕ) (_hi : i ≤ T) :
    Accurate (primal (p.C i) (shift B R u i)) (p.program B R T L u i).mat (theta L) := by
  have h0 := hs.increase (shift_min hB hR hs.positive i)
  rw [program]
  split
  next he =>
    have hq := Good.correct h hB hR hs (i+1) he
    exact descend_accurate h0 (shift_mono hB hs.positive R (Nat.le_succ i))
      (h.cSize _ he) (h.fSize i he) hq (h.matched hB hR hs.positive he)
  next => exact (exact_valid _ h0.positive L).2.1
termination_by T-i

def raw (p : Ladder n) (A : Mat n) (B R T L : ℕ) (u : ℝ) (i : ℕ) :=
  let v := shift B R u i
  descend A (p.P i) (p.C i) v v L (p.program B R T L u i)

theorem raw_valid (p : Ladder n) (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : 0 < u)
    (T L i : ℕ) : (p.raw A B R T L u i).Valid :=
  descend_valid _ _ _ (hu.trans_le (shift_min hB hR hu i)) le_rfl _
    (p.valid hB hR hu T L i)


theorem Good.raw_correct (h : p.Good A D B R T u) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hs : Scale n L j u) (i : ℕ) (hi : i ≤ T) :
    Accurate (primal A (shift B R u i)) (p.raw A B R T L u i).mat (theta L) := by
  have h0 := hs.increase (shift_min hB hR hs.positive i)
  refine descend_accurate h0 le_rfl (h.cSize _ hi) (h.pSize i hi) (h.correct hB hR hs i hi) ?_
  rcases hi.eq_or_lt with rfl | hi
  · exact raw_match h0.positive h.last_error h.last h.finalCol
  · refine raw_match h0.positive ?_ (h.first i hi) (h.column hi.le)
    intro x
    rw [sub_self, zero_mulVec, len2, zero_dotProduct]
    exact mul_nonneg (mul_nonneg (by norm_num) h0.positive.le) (len2_nonneg _)

theorem raw_work (p : Ladder n) (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : 0 < u)
    (T i : ℕ) (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) :
    ((p.raw A B R T L u i).cost:ℝ) ≤ B *
      ((p.time B R T L u i:ℝ) + p.width T i + footprint A (p.P i)) := by
  have hv := hu.trans_le (shift_min hB hR hu i)
  have ht := descend_work (q := p.program B R T L u i)
    (le_refl (footprint A (p.P i))) (p.width_ge T i) hv le_rfl hL hb
  rw [div_self hv.ne', Real.sqrt_one, mul_one] at ht
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht

end Ladder
end KE01.Recursive
