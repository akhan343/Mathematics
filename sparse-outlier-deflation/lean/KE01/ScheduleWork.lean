import KE01.Output

/-! Application counts for an actual Ladder. The setup charge is kept
separate. It includes all terminal construction and all non-probe setup
such as rate calculation, random draws and sparse data assembly. -/

noncomputable section
open Matrix Finset KE01.Recursive KE01.Power
namespace KE01.Schedule

variable {n m L B R T k i N : ℕ} {A : Mat n} {u v κ η ω s H : ℝ}
variable {p : Ladder n}

/-- The row samples do not replicate input coordinates. -/
def SparseRows (A : Mat n) (p : Ladder n) (T : ℕ) : Prop :=
  ∀ i ≤ T, p.rows i ≤ n ∧ nnz (p.P i) ≤ nnz A

theorem sparse_footprint (hp : SparseRows A p T) (hi : i ≤ T)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) : footprint A (p.P i) ≤ 6 * nnz A := by
  obtain ⟨hr,hz⟩ := hp i hi
  unfold footprint
  omega

theorem join_nnz (X : Stack.Rect n k) (Y : Stack.Rect m k) :
    nnz (Stack.join X Y) = nnz X + nnz Y := by
  rw [nnz, Fin.sum_univ_add]
  simp only [nnz, rowWidth, Stack.join_left, Stack.join_right]

/-- Refinement for DᵀD + vI, switch to DDᵀ + vI, second refinement. -/
def columnCode (D : Stack.Rect m n) (v : ℝ) (q : Code n) (L : ℕ) : Code m :=
  let h := improve (gram D v) q 1 L
  improve (gram Dᵀ v) (side D v h) 1 L

theorem column_valid (D : Stack.Rect m n) (hv : 0 < v) {q : Code n}
    (hq : q.Valid) : (columnCode D v q L).Valid :=
  improve_valid le_rfl (gram_valid _ _) (side_valid D hv
    (improve_valid le_rfl (gram_valid _ _) hq L)) L

private theorem column_slots (D : Stack.Rect m n) (q : Code n)
    (hn : 1 ≤ n) (hN : n ≤ N) (hm : m ≤ 2*n) (hd : nnz D ≤ 2*N) :
    (columnCode D v q L).cost ≤
      (Recursive.degree 1 L + 1)^2 * (q.cost + 200*N) := by
  let d := Recursive.degree 1 L + 1
  let x := 4*nnz D + 2*n + q.cost + 16*n + 32
  let y := 4*nnz D + 2*m + (4*nnz D + 2*m + 1) + 16*m + 32
  have h₀ : y ≤ d*y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₁ : x+y ≤ q.cost + 200*N := by unfold x y; omega
  have h₂ : d*x+y ≤ d*(q.cost + 200*N) :=
    (Nat.add_le_add_left h₀ _).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h₁)
  dsimp only [columnCode, improve, gram, side]
  rw [nnz_trans, sq, mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ h₂
  unfold y d x
  omega

theorem column_cost (D : Stack.Rect m n) (q : Code n) (v : ℝ)
    (hn : 1 ≤ n) (hN : n ≤ N) (hm : m ≤ 2*n) (hd : nnz D ≤ 2*N)
    (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) :
    (columnCode D v q L).cost ≤ B * (q.cost + 200*N) := by
  have hx := degree_estimate hL le_rfl
  rw [Real.sqrt_one, mul_one] at hx
  have hq : Recursive.degree 1 L + 1 ≤ 110000*L := by exact_mod_cast hx
  have hv : Recursive.degree 1 L + 1 ≤ 2000000*L := by omega
  exact (column_slots D q hn hN hm hd).trans (Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_left hv 2).trans hb))

/-- Each sign response uses two sparse products, the shifted augmentation,
a linear inverse application, squaring, accumulation and block averaging.
The averaging division is reserved per coordinate on every probe. -/
def probeSlots (X : Stack.Rect m n) (q : Code n) :=
  4*nnz X + 2*n + 3*m + q.cost

/-- Both probe sets for an interior level. The raw inverse is supplied by
the next suffix at the upper shift v. -/
def sketchSlots (A : Mat n) (p : Ladder n) (B R T L : ℕ) (u : ℝ) (i : ℕ) :=
  let D := Stack.join (p.P i) (p.P (i+1))
  let v := Recursive.shift B R u (i+1)
  let q := p.raw A B R T L u (i+1)
  256 * (100*L+1) * (probeSlots A q + probeSlots Dᵀ (columnCode D v q L))

theorem sketch_slot_bound (hp : SparseRows A p T) (hi : i < T)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) :
    let q := p.raw A B R T L u (i+1)
    sketchSlots A p B R T L u i ≤
      26000 * L * (q.cost + 24*nnz A + B*(q.cost+200*nnz A)) := by
  intro q
  let D := Stack.join (p.P i) (p.P (i+1))
  let v := Recursive.shift B R u (i+1)
  obtain ⟨h₁,h₂⟩ := hp i hi.le
  obtain ⟨h₃,h₄⟩ := hp (i+1) hi
  have hm : p.rows i + p.rows (i+1) ≤ 2*n := by omega
  have hd : nnz D ≤ 2*nnz A := by unfold D; rw [join_nnz]; omega
  have hc := column_cost D q v hn hN hm hd hL hb
  apply Nat.mul_le_mul (by omega : 256*(100*L+1) ≤ 26000*L)
  change probeSlots A q + probeSlots Dᵀ (columnCode D v q L) ≤ _
  unfold probeSlots
  rw [nnz_trans]
  omega

/-- All scheduled power calls, with an application of sQ and the final
Rayleigh certificate, and one final solve including its residual test. -/
def outputSlots (A : Mat n) (q : Code n) (s κ : ℝ) (L : ℕ) (b : Vec n) :=
  1000*L * (10*L*((last A q s κ L).cost + n) + (2*nnz A + 4*n + 2)) +
    (answer A q κ L b).ops + (2*nnz A + 5*n + 2)

theorem answer_slots (A : Mat n) {q : Code n} (hq : q.Valid) (κ : ℝ) (L : ℕ) (b : Vec n) :
    (answer A q κ L b).ops ≤ 2 * nnz A + (last A q 0 κ L).cost := by
  dsimp only [answer]
  rw [mv_ops, nnz_trans]
  exact Nat.add_le_add_left ((last_valid _ hq _ _ _).2 _) _

/-- A majorant for the κ-weighted cost of an input-level application.
No spectral comparison or accuracy hypothesis is used. -/
theorem raw_charge (hp : SparseRows A p T) (hi : i ≤ T)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : 0 < u) (hκ : 1 ≤ κ)
    (h₁ : (nnz A:ℝ) * κ ≤ H)
    (h₂ : κ * ((p.time B R T L u i:ℝ) + p.width T i) ≤ H) :
    κ * (p.raw A B R T L u i).cost ≤ 7 * B * H := by
  have hf : (footprint A (p.P i):ℝ) ≤ 6 * nnz A := by
    exact_mod_cast sparse_footprint hp hi hn hN
  have hκ' : 0 ≤ κ := by linarith
  have h := p.raw_work (A:=A) hB hR hu T i hL hb
  refine (mul_le_mul_of_nonneg_left h hκ').trans ?_
  rw [mul_left_comm, mul_add κ, show 7*(B:ℝ)*H = B*(7*H) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₂,h₁,mul_le_mul_of_nonneg_left hf hκ']

theorem sketch_charge (hp : SparseRows A p T) (hi : i < T)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B)
    (hB : 1 ≤ B) (hH : 0 ≤ H) (h₁ : (nnz A:ℝ) ≤ H)
    (h₂ : ((p.raw A B R T L u (i+1)).cost:ℝ) ≤ 7 * B * H) :
    (sketchSlots A p B R T L u i:ℝ) ≤ 10^7 * L * (B:ℝ)^2 * H := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (sketch_slot_bound (R:=R) (u:=u) hp hi hn hN hL hb)
  push_cast at h
  have hB' : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have h₃ := le_mul_of_one_le_left hH hB'
  have h₄ := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg B) hH) hB'
  have h₅ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) B)
  have h₆ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) B)
  refine h.trans ?_
  rw [show (10:ℝ)^7 * L * (B:ℝ)^2 * H = L * (10^7 * (B:ℝ)^2 * H) by ring,
    mul_comm (26000:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hH,h₁,h₂,h₃,h₄,h₅,h₆]


theorem output_charge {q : Code n} (hq : q.Valid) (b : Vec n) (s : ℝ)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) (hL : 1 ≤ L) (hκ : 1 ≤ κ)
    (h₁ : (nnz A:ℝ) * κ ≤ H) (h₂ : κ * q.cost ≤ 7 * H) :
    (outputSlots A q s κ L b:ℝ) ≤ 5*10^11 * (L:ℝ)^3 * H := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) ≤ nnz A := by exact_mod_cast hN
  have hκ' : 0 ≤ κ := by linarith
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₃ : (nnz A:ℝ) ≤ H := (le_mul_of_one_le_right (by positivity) hκ).trans h₁
  have h₄ := mul_le_mul_of_nonneg_right hN' hκ'
  have h₅ := mul_le_mul_of_nonneg_right hn' hκ'
  have hH : 0 ≤ H := by linarith
  have hV := le_mul_of_one_le_left hH hL'
  have hW := le_mul_of_one_le_left (show 0 ≤ (L:ℝ)*H by positivity) hL'
  have hX := le_mul_of_one_le_left (show 0 ≤ (L:ℝ)*(L*H) by positivity) hL'
  have hc (v : ℝ) : ((last A q v κ L).cost:ℝ) ≤ 34000000*L*H := by
    refine (last_cost A q v hL hκ).trans ?_
    rw [mul_assoc, mul_comm (550000:ℝ), mul_assoc, mul_comm (34000000:ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h₁,h₂,h₄,h₅,hH]
  have hanswer := Nat.cast_le (α:=ℝ) |>.mpr (answer_slots A hq κ L b)
  push_cast at hanswer
  have hpower :
      10*(L:ℝ)*((last A q s κ L).cost + (n:ℝ)) + (2*nnz A + 4*n + 2) ≤
          350000000 * (L:ℝ)^2 * H := by
    have hl := Nat.cast_nonneg (α:=ℝ) L
    linarith only [hn',hN',h₃,hV,hW,hH,mul_le_mul_of_nonneg_left (hc s) hl,
      mul_le_mul_of_nonneg_left (hN'.trans h₃) hl]
  unfold outputSlots
  push_cast
  linarith only [hn',hN',h₃,hV,hW,hX,hH,hanswer,hc 0,
    mul_le_mul_of_nonneg_left hpower (Nat.cast_nonneg (α:=ℝ) L)]

/-- Interior sketch calls, all power starts and one attempted output.
Setup (including the separate terminal descent) is added by the outer sum. -/
def calls (A : Mat n) (p : Ladder n) (B R T L : ℕ) (s κ : ℝ) (b : Vec n) : ℕ :=
  let u := baseShift s κ
  (∑ i ∈ range T, sketchSlots A p B R T L u i) +
    outputSlots A (p.raw A B R T L u 0) s κ L b

theorem calls_charge (b : Vec n) (hp : SparseRows A p T)
    (hn : 1 ≤ n) (hN : n ≤ nnz A) (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hs : 0 < s) (hκ : 1 ≤ κ) (hT : T ≤ L)
    (h₁ : (nnz A:ℝ) * κ ≤ H)
    (h₂ : ∀ i ≤ T, κ * ((p.time B R T L (baseShift s κ) i:ℝ) + p.width T i) ≤ H) :
    (calls A p B R T L s κ b:ℝ) ≤ 10^12 * (L:ℝ)^3 * (B:ℝ)^2 * H := by
  let a := baseShift s κ
  have hu : 0 < a := hs.trans_le (le_baseShift hs hκ)
  have h₃ : (nnz A:ℝ) ≤ H := (le_mul_of_one_le_right (by positivity) hκ).trans h₁
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans h₃
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hraw (i) (hi : i ≤ T) :
      κ * (p.raw A B R T L a i).cost ≤ 7 * B * H :=
    raw_charge hp hi hn hN hL hb hB hR hu hκ h₁ (h₂ i hi)
  have hsketch (i) (hi : i ∈ range T) :
      (sketchSlots A p B R T L a i:ℝ) ≤ 10^7 * L * (B:ℝ)^2 * H :=
    sketch_charge hp (mem_range.mp hi) hn hN hL hb hB hH h₃
      ((le_mul_of_one_le_left (by positivity) hκ).trans (hraw _ (mem_range.mp hi)))
  have hsum := sum_le_sum hsketch
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hupp : (T:ℝ) ≤ (L:ℝ)^2 := (Nat.cast_le.mpr hT).trans
    (by nlinarith)
  have hi := hsum.trans (mul_le_mul_of_nonneg_right hupp (by positivity))
  have huv : (B:ℝ)*H ≤ (B:ℝ)^2*H := mul_le_mul_of_nonneg_right (by nlinarith) hH
  have ho := output_charge (p.raw_valid hB hR hu T L 0) b s hn hN hL hκ
    (h₁.trans ((le_mul_of_one_le_left hH hB').trans huv))
    ((hraw 0 (Nat.zero_le _)).trans (by linarith only [huv]))
  unfold calls
  dsimp only
  rw [Nat.cast_add, Nat.cast_sum]
  have h₀ : 0 ≤ (L:ℝ)^3 * (B:ℝ)^2 * H := by positivity
  unfold a at hi ho
  linarith only [hi,ho,h₀]

end KE01.Schedule
