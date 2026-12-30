import KE01.ChainCost

/-!
Integer schedule for the two-sided sampling recurrence. Both stopping indices
are least hits of decidable integer inequalities. No singular value, real
logarithm or square root is needed to compute B, R, T or the scale ratios.
-/

namespace KE01.Schedule

variable {n N k x C L B R i e : ℕ}

/-- Equivalent, for positive k, to x ≥ min(n/k, √(N/k)). -/
abbrev covers (n N k x : ℕ) : Prop := n ≤ x*k ∨ N ≤ x^2*k

private theorem exists_cover (n N : ℕ) (hk : 1 ≤ k) : ∃ i : ℕ, covers n N k (4^i) :=
  ⟨Nat.clog 4 n, Or.inl ((Nat.le_pow_clog (by decide : 1 < 4) n).trans
    (Nat.le_mul_of_pos_right _ hk))⟩

/-- An integer comparison loop. The zero branch is outside the schedule's domain. -/
def roundExp (n N k : ℕ) : ℕ :=
  if hk : 1 ≤ k then Nat.find (exists_cover n N hk) else 0

def rounded (n N k : ℕ) : ℕ := 4 ^ roundExp n N k

/-- Least power of four at least (CL)². -/
def base (C L : ℕ) : ℕ := 4 ^ Nat.clog 4 ((C*L)^2)

private theorem exists_depth (hB : 1 < B) (R : ℕ) : ∃ i : ℕ, R ≤ B^(i^2) :=
  ⟨Nat.clog B R, (Nat.le_pow_clog hB R).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) _))⟩

/-- The first index where the untruncated power reaches R. -/
def depth (B R : ℕ) : ℕ :=
  if hB : 1 < B then Nat.find (exists_depth hB R) else 0

def rhoN (B R i : ℕ) : ℕ := min (B^(i^2)) R

def ratioN (B R i : ℕ) : ℕ := rhoN B R (i+1) / rhoN B R i

theorem base_spec (hC : 2 ≤ C) (hL : 1 ≤ L) :
    4 ≤ base C L ∧ (C*L)^2 ≤ base C L ∧ base C L < 4*(C*L)^2 := by
  have hCL : 2 ≤ C*L := hC.trans (Nat.le_mul_of_pos_right _ hL)
  have hp : 4 ≤ (C*L)^2 := Nat.pow_le_pow_left hCL 2
  have hb := Nat.le_pow_clog (by decide : 1 < 4) ((C*L)^2)
  refine ⟨hp.trans hb, hb, ?_⟩
  have ht := Nat.pow_pred_clog_lt_self 4 (show 1 < (C*L)^2 by omega)
  have hj := Nat.clog_pos (by decide : 1 < 4) (show 1 < (C*L)^2 by omega)
  cases h : Nat.clog 4 ((C*L)^2) with
  | zero => omega
  | succ j =>
    unfold base
    rw [h, pow_succ, mul_comm]
    rw [h] at ht
    exact Nat.mul_lt_mul_of_pos_left ht (by decide)

theorem base_minimal (h : (C*L)^2 ≤ 4^e) : base C L ≤ 4^e :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h)

theorem rounded_covers (hk : 1 ≤ k) : covers n N k (rounded n N k) := by
  rw [rounded, roundExp, dite_eq_left hk]
  exact Nat.find_spec (exists_cover n N hk)

theorem rounded_minimal (hk : 1 ≤ k) (he : covers n N k (4^e)) :
    rounded n N k ≤ 4^e := by
  rw [rounded, roundExp, dite_eq_left hk]
  exact Nat.pow_le_pow_right (by decide) (Nat.find_min' (exists_cover n N hk) he)

theorem roundExp_pos (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N) :
    0 < roundExp n N k := by
  by_contra! h
  have he : roundExp n N k = 0 := by omega
  have h' := rounded_covers (n := n) (N := N) hk
  simp [rounded, he, covers] at h'
  omega

theorem rounded_gt_one (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N) :
    1 < rounded n N k :=
  one_lt_pow₀ (by decide) (roundExp_pos hk hkn hn).ne'

theorem covers_iff (hk : 1 ≤ k) :
    covers n N k x ↔ min ((n:ℝ)/k) (Real.sqrt ((N:ℝ)/k)) ≤ (x:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  rw [min_le_iff, div_le_iff₀ hk', Real.sqrt_le_iff, div_le_iff₀ hk',
      and_iff_right (Nat.cast_nonneg x)]
  unfold covers
  norm_cast

theorem rounded_spec (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N) :
    min ((n:ℝ)/k) (Real.sqrt ((N:ℝ)/k)) ≤ (rounded n N k : ℝ) ∧
    (rounded n N k : ℝ) < 4 * min ((n:ℝ)/k) (Real.sqrt ((N:ℝ)/k)) := by
  refine ⟨(covers_iff hk).mp (rounded_covers hk), ?_⟩
  have hp := roundExp_pos hk hkn hn
  cases he : roundExp n N k with
  | zero => omega
  | succ e =>
    have hprev : ¬ covers n N k (4^e) := by
      intro h
      have := rounded_minimal hk h
      rw [rounded, he] at this
      exact (Nat.pow_lt_pow_right (by decide : 1 < 4) (Nat.lt_succ_self e)).not_ge this
    have hlt := lt_of_not_ge (mt (covers_iff hk).mpr hprev)
    rw [rounded, he, pow_succ, mul_comm, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_left hlt (by norm_num)

theorem rounded_le (hk : 1 ≤ k) (hn : n ≤ 2^L) : rounded n N k ≤ 4^L :=
  rounded_minimal hk (Or.inl ((hn.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) L)).trans
    (Nat.le_mul_of_pos_right _ hk)))

theorem depth_least (hB : 1 < B) : R ≤ B ^ ((depth B R)^2) ∧
    ∀ i < depth B R, B^(i^2) < R := by
  rw [depth, dite_eq_left hB]
  exact ⟨Nat.find_spec (exists_depth hB R),
    fun _ hi => lt_of_not_ge (Nat.find_min (exists_depth hB R) hi)⟩

theorem depth_le_of_le (hB : 1 < B) (h : R ≤ B^(i^2)) : depth B R ≤ i := by
  rw [depth, dite_eq_left hB]
  exact Nat.find_min' (exists_depth hB R) h

theorem depth_pos (hB : 1 < B) (hR : 1 < R) : 1 ≤ depth B R := by
  by_contra! h
  have hm := (depth_least (R := R) hB).1
  rw [show depth B R = 0 by omega] at hm
  simp at hm
  omega

theorem depth_le (hB : 4 ≤ B) (hR : R ≤ 4^L) : depth B R ≤ L :=
  depth_le_of_le (by omega) ((hR.trans (Nat.pow_le_pow_left hB _)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) L)))

theorem depth_rpow (hB : 1 < B) (hR : 1 < R) :
    (B:ℝ)^(((depth B R:ℝ)-1)^2) ≤ (R:ℝ) := by
  have hp := depth_pos hB hR
  have h := (depth_least (R := R) hB).2 (depth B R - 1) (by omega)
  have hc : (B:ℝ)^((((depth B R - 1)^2:ℕ):ℝ)) ≤ R := by
    rw [Real.rpow_natCast]
    exact_mod_cast h.le
  rw [Nat.cast_pow, Nat.cast_sub hp, Nat.cast_one] at hc
  exact hc

@[simp] theorem rhoN_start (B : ℕ) (hR : 1 ≤ R) : rhoN B R 0 = 1 := by
  simp [rhoN, min_eq_left hR]

theorem rhoN_last (hB : 1 < B) (R : ℕ) : rhoN B R (depth B R) = R :=
  min_eq_right (depth_least hB).1

theorem rhoN_early (hB : 1 < B) (hi : i < depth B R) : rhoN B R i = B^(i^2) :=
  min_eq_left ((depth_least hB).2 i hi).le

theorem rhoN_mono (hB : 1 ≤ B) (R : ℕ) : Monotone (rhoN B R) :=
  fun _ _ hij => min_le_min (Nat.pow_le_pow_right hB (Nat.pow_le_pow_left hij 2)) le_rfl

theorem rhoN_pos (hB : 1 ≤ B) (hR : 1 ≤ R) (i : ℕ) : 0 < rhoN B R i :=
  lt_min (Nat.one_le_pow _ B hB) hR

theorem rhoN_cast (B R i : ℕ) :
    (rhoN B R i:ℝ) = ChainCost.rho B R i := by
  unfold rhoN ChainCost.rho
  rw [Nat.cast_min, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_pow]

theorem ratio_bound (hB : 1 < B) (hi : i < depth B R) :
    rhoN B R (i+1) ≤ B^(2*i+1) * rhoN B R i := by
  rw [rhoN_early hB hi, ← pow_add, show 2*i + 1 + i^2 = (i+1)^2 by ring]
  exact min_le_left _ _

theorem rhoN_power (i : ℕ) :
    ∃ a : ℕ, rhoN (base C L) (rounded n N k) i = 4^a := by
  unfold rhoN base rounded
  rw [← pow_mul]
  rcases le_total (4 ^ (Nat.clog 4 ((C*L)^2) * i^2)) (4 ^ roundExp n N k) with h|h
  · exact ⟨_, min_eq_left h⟩
  · exact ⟨_, min_eq_right h⟩

theorem ratioN_spec (i : ℕ) :
    let B := base C L
    let R := rounded n N k
    (∃ a : ℕ, ratioN B R i = 4^a) ∧
    (ratioN B R i:ℝ) = ChainCost.rho B R (i+1) / ChainCost.rho B R i := by
  intro B R
  have hB : 1 ≤ B := Nat.one_le_pow _ 4 (by decide)
  obtain ⟨a, ha⟩ := rhoN_power (n:=n) (N:=N) (k:=k) (C:=C) (L:=L) i
  obtain ⟨b, hb⟩ := rhoN_power (n:=n) (N:=N) (k:=k) (C:=C) (L:=L) (i+1)
  have hab : a ≤ b := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
    rw [← ha, ← hb]
    exact rhoN_mono hB R (Nat.le_succ i)
  have hd : rhoN B R i ∣ rhoN B R (i+1) := by
    change rhoN (base C L) (rounded n N k) i ∣ rhoN (base C L) (rounded n N k) (i+1)
    rw [ha, hb]
    exact Nat.pow_dvd_pow 4 hab
  refine ⟨⟨b-a, ?_⟩, ?_⟩
  · unfold ratioN B R
    rw [ha, hb, Nat.pow_div hab (by decide)]
  · rw [← rhoN_cast, ← rhoN_cast, ratioN, Nat.cast_div hd]
    exact Nat.cast_ne_zero.mpr (rhoN_pos hB (show 1 ≤ R from Nat.one_le_pow _ 4 (by decide)) i).ne'

end KE01.Schedule
