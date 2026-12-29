module

public import TR31.Bridge
public import TR31.Propagation

/-!
# The finite reduction in arbitrary exterior degree

At level i there are i cuts of width k in dimension m + i k. The free group has
S i m points and each cut has its own group of S (i - 1) m points.
U i m specifies a required nonzero minor. The hypotheses in `Seeds` are finite,
and the conclusion of `of_two_schemes` covers all dimensions from the starting
dimension onward and every rank.
-/

@[expose] public section
namespace TR31.Split

def cuts (k t : ℕ) := t * k

def groupCounts (S : ℕ → ℕ → ℕ) (i m t : ℕ) :=
  if t = 0 then S i m else S (i - 1) m

/-- A single integer minor test at the indicated induction level. -/
def Level (p k : ℕ) (S U : ℕ → ℕ → ℕ) (i m : ℕ) :=
  W p (cuts k) i (m + i * k) (groupCounts S i m) (U i m)

/-- The two count recurrences and conditions to reuse a single top-level minor.
The top numbers of points may grow, while the required minor order stays fixed. -/
structure Scheme (p k m₀ : ℕ) (S U : ℕ → ℕ → ℕ) : Prop where
  stepS : ∀ i, i < p → ∀ m, m₀ ≤ m → S i (m+k) = S i m + S (i+1) m
  stepU : ∀ i, i < p → ∀ m, m₀ ≤ m → U i (m+k) = U i m + U (i+1) m
  topFree : ∀ m, m₀ ≤ m → S p m₀ ≤ S p m
  topTagged : ∀ m, m₀ ≤ m → S (p-1) m₀ ≤ S (p-1) m
  topOrder : ∀ m, m₀ ≤ m → U p m = U p m₀

/-- Exactly p times k minor tests plus the one test at level p. -/
structure Seeds (p k m₀ : ℕ) (S U : ℕ → ℕ → ℕ) : Prop where
  strip : ∀ i, i < p → ∀ m, m₀ ≤ m → m < m₀ + k → Level p k S U i m
  top : Level p k S U p m₀

variable {p k m₀ i m : ℕ} {S U T V : ℕ → ℕ → ℕ}

theorem Scheme.of_constant
    (stepS : ∀ i, i < p → ∀ n, m₀ ≤ n → S i (n+k) = S i n + S (i+1) n)
    (stepU : ∀ i, i < p → ∀ n, m₀ ≤ n → U i (n+k) = U i n + U (i+1) n)
    (zero : ∀ n, m₀ ≤ n → S p n = 0)
    (tagged : ∀ n, m₀ ≤ n → S (p-1) n = S (p-1) m₀)
    (order : ∀ n, m₀ ≤ n → U p n = U p m₀) :
    Scheme p k m₀ S U :=
  ⟨stepS, stepU, fun n hn ↦ by rw [zero n hn, zero m₀ le_rfl],
    fun n hn ↦ (tagged n hn).ge, order⟩

theorem Scheme.advance (sys : Scheme p k m₀ S U) (hi : i < p) (hm : m₀ ≤ m)
    (A : Level p k S U i m) (B : Level p k S U (i+1) m) :
    Level p k S U i (m+k) := by
  have hB : W p (cuts k) (i+1) (m+i*k+k) (groupCounts S (i+1) m) (U (i+1) m) := by
    simpa only [Level, Nat.succ_mul, Nat.add_assoc] using B
  have he : Monotone (cuts k) := fun _ _ h ↦ Nat.mul_le_mul_right k h
  have he0 : cuts k 0 = 0 := Nat.zero_mul k
  have hk : cuts k (i+1) = cuts k i + k := Nat.succ_mul i k
  have hn : groupCounts S (i+1) m (i+1) = groupCounts S i m 0 := by simp [groupCounts]
  have hw := glue he he0 hk hn A hB
  unfold Level
  rw [sys.stepU _ hi _ hm, show m+k+i*k = m+i*k+k by omega]
  apply hw.extend le_rfl
  intro t ht
  by_cases h : t = 0
  · simp [groupCounts, h, sys.stepS i hi m hm]
  · have hlt : i-1 < p := by omega
    simp only [groupCounts, ite_eq_right h, Nat.add_sub_cancel, sys.stepS _ hlt _ hm,
      show i-1+1 = i by omega]
    exact le_rfl

theorem Scheme.at_top (sys : Scheme p k m₀ S U) (base : Seeds p k m₀ S U)
    (hm : m₀ ≤ m) : Level p k S U p m := by
  unfold Level
  rw [sys.topOrder m hm]
  apply W.extend base.top (Nat.add_le_add_right hm _)
  intro t _
  unfold groupCounts
  split
  · exact sys.topFree m hm
  · exact sys.topTagged m hm

theorem Scheme.all_levels (sys : Scheme p k m₀ S U) (hk : 0 < k)
    (base : Seeds p k m₀ S U) (hi : i ≤ p) (hm : m₀ ≤ m) :
    Level p k S U i m := by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact sys.at_top base hm
    by_cases h : m < m₀+k
    · exact base.strip i hi m hm h
    obtain ⟨n, rfl⟩ : ∃ n, m = n+k := ⟨m-k, by omega⟩
    exact sys.advance hi (by omega)
      (ih n (by omega) hi.le (by omega)) (ih n (by omega) hi (by omega))

theorem Scheme.rank_lower (sys : Scheme p k m₀ S U) (hk : 0 < k)
    (base : Seeds p k m₀ S U) (hm : m₀ ≤ m) :
    U 0 m ≤ secRank p m (S 0 m) := by
  have h := sys.all_levels hk base (Nat.zero_le p) hm
  rw [Level, Nat.zero_mul, Nat.add_zero] at h
  exact h.lower

/-- Adjacent lower and upper tests imply nondefectivity simultaneously for every
rank, at every ambient dimension from m₀ onward. -/
theorem of_two_schemes (hp : 0 < p) (hp₀ : p ≤ m₀) (hk : 0 < k)
    (low : Scheme p k m₀ S U) (high : Scheme p k m₀ T V)
    (lo : Seeds p k m₀ S U) (hi : Seeds p k m₀ T V)
    (hlo : ∀ n, m₀ ≤ n → S 0 n * (p * (n - p) + 1) ≤ U 0 n)
    (hhi : ∀ n, m₀ ≤ n → n.choose p ≤ V 0 n)
    (hgap : ∀ n, m₀ ≤ n → T 0 n ≤ S 0 n + 1)
    (hm : m₀ ≤ m) (s : ℕ) : secantDim p m s = expectedDim p m s := by
  have hA := (hlo _ hm).trans (low.rank_lower hk lo hm)
  have hB := ((hhi _ hm).trans (high.rank_lower hk hi hm)).trans
    (secRank_mono p m (hgap _ hm))
  rw [secantDim_eq_secRank]
  exact_mod_cast of_endpoints p m _ (secRank_one p m hp (hp₀.trans hm)).le hA hB s

end TR31.Split
