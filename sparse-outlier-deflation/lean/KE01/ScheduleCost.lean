import KE01.Schedule

/-!
Integer size tests and their consequences for the numerical edge recurrence.
The tests and local work bounds are hypotheses. This file does not prove a
sampling theorem or count any unrepresented preprocessing costs.
-/

namespace KE01.Schedule

variable {B R L T n N k C s : ℕ} {t w : ℕ → ℕ}

/-- The multiplier C₆ L¹⁰ in the two size tests. -/
def capScale (L : ℕ) : ℕ := 10^30 * L^10

/-- One terminal matrix with rows r, columns c and z stored nonzero entries. -/
def TerminalCap (L k W : ℕ) : Prop :=
  ∃ r c z : ℕ, W = 1 + r + c + z + c^2 ∧ z ≤ r*c ∧
    r ≤ capScale L * k ∧ c ≤ capScale L * k

/-- The interior test has been multiplied by the positive integer ρᵢ. -/
structure Caps (B R T L N k : ℕ) (w : ℕ → ℕ) : Prop where
  interior : ∀ i < T, w i * rhoN B R i ≤
    capScale L * B^(4*i+6) * (N + rhoN B R i * k^2)
  terminal : TerminalCap L k (w T)

/-- Charge each level for its own matrix and the next suffix. -/
structure Edges (B R T : ℕ) (w t : ℕ → ℕ) : Prop where
  step : ∀ i < T, (t i:ℝ) + w i ≤
    B * Real.sqrt ((rhoN B R (i+1):ℝ) / rhoN B R i) *
      ((t (i+1):ℝ) + w (i+1) + w i)
  last : t T ≤ B * w T

def allowance (B L : ℕ) : ℕ := (B+1) * 5 * (capScale L)^2

theorem capScale_pos (hL : 1 ≤ L) : 1 ≤ capScale L := by
  unfold capScale
  exact Nat.succ_le_of_lt (by positivity)

theorem capScale_le (B L : ℕ) : capScale L ≤ allowance B L :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem TerminalCap.size {W : ℕ} (h : TerminalCap L k W) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    W ≤ 5 * (capScale L)^2 * k^2 := by
  obtain ⟨r,c,z,rfl,hz,hr,hc⟩ := h
  let m := capScale L * k
  have hm : 1 ≤ m := one_le_mul_of_one_le_of_one_le (capScale_pos hL) hk
  have hm2 : m ≤ m^2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
  have hz' : z ≤ m^2 := hz.trans (by rw [sq]; exact Nat.mul_le_mul hr hc)
  have hc' : c^2 ≤ m^2 := Nat.pow_le_pow_left hc _
  rw [mul_assoc, ← mul_pow]
  change 1+r+c+z+c^2 ≤ 5*m^2
  have hr' := hr.trans hm2
  have hc'' := hc.trans hm2
  omega

theorem Edges.end_cost (h : Edges B R T w t)
    (hc : TerminalCap L k (w T)) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    t T + w T ≤ allowance B L * k^2 := by
  calc
    _ ≤ (B+1) * w T := by rw [add_mul, one_mul]; exact Nat.add_le_add_right h.last _
    _ ≤ (B+1) * (5 * (capScale L)^2 * k^2) := Nat.mul_le_mul_left _ (hc.size hL hk)
    _ = _ := by unfold allowance; ring

/-- The real-valued cap used by ChainCost agrees with the integer test. -/
theorem interior_iff {i : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) :
    w i * rhoN B R i ≤ capScale L * B^(4*i+6) * (N + rhoN B R i * k^2) ↔
    (w i:ℝ) ≤ capScale L * ((B:ℝ)^(4*(i:ℝ)+6) *
      ((N:ℝ) / ChainCost.rho B R i + (k:ℝ)^2)) := by
  have hp : 0 < (rhoN B R i:ℝ) := by exact_mod_cast rhoN_pos hB hR i
  have he : (B:ℝ)^(4*(i:ℝ)+6) = (↑(B^(4*i+6)):ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat]
  rw [he, ← rhoN_cast, ← mul_le_mul_iff_of_pos_right hp]
  conv_rhs => rhs; rw [mul_assoc, mul_assoc, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm ((k:ℝ)^2),
    ← mul_assoc]
  exact_mod_cast Iff.rfl

theorem Caps.interior_real (h : Caps B R (depth B R) L N k w)
    (hB : 1 < B) (hR : 1 ≤ R) :
    ∀ i < depth B R, (w i:ℝ) ≤ allowance B L *
      ((B:ℝ)^(4*(i:ℝ)+6) * ((N:ℝ) / (B:ℝ)^((i:ℝ)^2) + (k:ℝ)^2)) := by
  intro i hi
  have hh := (interior_iff hB.le hR).mp (h.interior i hi)
  have he : ChainCost.rho B R i = (B:ℝ)^((i:ℝ)^2) := by
    rw [← rhoN_cast, rhoN_early hB hi, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_pow]
  rw [he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast capScale_le B L

/-- Before s the comparison sequence holds tₛ + Wₛ fixed. This allows the
same telescoping inequality to bound each suffix, including s = T. -/
noncomputable def held (t w : ℕ → ℕ) (s i : ℕ) : ℝ :=
  (t (max i s):ℝ) + w (max i s)

theorem ratio_ge_one (hB : 1 ≤ B) (hR : 1 ≤ R) (i : ℕ) :
    1 ≤ (B:ℝ) * Real.sqrt ((rhoN B R (i+1):ℝ) / rhoN B R i) := by
  have hp : 0 < (rhoN B R i:ℝ) := by exact_mod_cast rhoN_pos hB hR i
  apply one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB)
  rw [Real.one_le_sqrt, one_le_div hp]
  exact_mod_cast rhoN_mono hB R (Nat.le_succ i)

theorem Edges.held_step (h : Edges B R T w t) (hB : 1 ≤ B) (hR : 1 ≤ R) (s : ℕ) :
    ∀ i < T, held t w s i ≤ (B:ℝ) *
      Real.sqrt (ChainCost.rho B R (i+1) / ChainCost.rho B R i) *
        ((w i:ℝ) + held t w s (i+1)) := by
  intro i hi
  rw [← rhoN_cast, ← rhoN_cast]
  rcases le_or_gt s i with hs|hs
  · unfold held
    rw [max_eq_left hs, max_eq_left (by omega : s ≤ i+1), add_comm (w i:ℝ)]
    exact h.step i hi
  · unfold held
    rw [max_eq_right hs.le, max_eq_right (show i+1 ≤ s from hs)]
    refine (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (w i))).trans ?_
    exact le_mul_of_one_le_left (by positivity) (ratio_ge_one hB hR i)

noncomputable section

/-- Direct application of the analytical recurrence theorem. All terms in
the edge and terminal hypotheses are in the original integer dimensions. -/
theorem suffix_regime {κ η ω : ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N) (hL : 1 ≤ L)
    (hκ : 0 ≤ κ) (hη : 0 < η) (hreg : κ ≤ (k:ℝ) ^ (ω - 7/3 - η))
    (hB : 1 < B) (hR : R = rounded n N k) (hT : T = depth B R)
    (hc : Caps B R T L N k w) (he : Edges B R T w t) (hs : s ≤ T) :
    κ * ((t s:ℝ) + w s) ≤ (T+1:ℝ) * allowance B L *
      ((B:ℝ)^26 + (4:ℝ)^((1:ℝ)/2+ChainCost.delta η) *
        (B:ℝ)^((12:ℝ)+25/(4*ChainCost.delta η))) * ((N:ℝ)*κ + (k:ℝ)^ω) := by
  have hr : 1 < R := hR.symm ▸ rounded_gt_one hk hkn hn
  have hm : (R:ℝ) ≤ 4 * min ((n:ℝ)/k) (Real.sqrt ((N:ℝ)/k)) := by
    rw [hR]; exact (rounded_spec hk hkn hn).2.le
  subst T
  have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast hB.le
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr.le
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have ht : held t w s (depth B R) ≤ (allowance B L:ℝ) * (k:ℝ)^2 := by
    rw [held, max_eq_left hs]
    exact_mod_cast he.end_cost hc.terminal hL hk
  have main := ChainCost.chain_regime (Nat.cast_nonneg n) (Nat.cast_nonneg N)
    hk' hκ hη hreg hb' hr' (Nat.cast_nonneg (allowance B L))
    (depth_rpow hB hr) hm (he.held_step hB.le hr.le s) (hc.interior_real hB hr.le) ht
  simpa only [held, max_eq_right (Nat.zero_le s)] using main

end

end KE01.Schedule
