import KE01.FastEmbedWalsh
import KE01.FastEmbedImport

/-! # Rademacher spreading of a fixed orthonormal frame

The sample space of signs is the full uniform Boolean cube.  The column
norm and the magnitude-one Walsh entries are all the tail argument uses.
-/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.FastEmbed
open Stack TracePower
variable {m d k L : ℕ}

section Events
variable {U V : Type} [Fintype U] [Fintype V]

def mass (p : History U) (E : U → Prop) : ℝ :=
  p.avg fun w => if E w then 1 else 0

theorem mass_filter (p : History U) (E : U → Prop) [DecidablePred E] :
    mass p E = ∑ w with E w, p.mass w := by
  rw [sum_filter, mass, History.avg]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : E i <;> simp [h]

theorem mass_mono (p : History U) {E F : U → Prop} (h : ∀ w, E w → F w) :
    mass p E ≤ mass p F := by
  apply p.mono
  intro w
  by_cases hw : E w
  · simp [hw,h w hw]
  · simp only [ite_eq_right hw]
    split <;> norm_num

theorem mass_or (p : History U) (E F : U → Prop) :
    mass p (fun w => E w ∨ F w) ≤ mass p E + mass p F := by
  unfold mass
  rw [← History.add]
  apply p.mono
  intro w
  by_cases he : E w <;> by_cases hf : F w <;> simp [he,hf]

theorem mass_union (p : History U) (E : V → U → Prop) :
    mass p (fun w => ∃ i, E i w) ≤ ∑ i, mass p (E i) := by
  unfold mass
  rw [← History.exchange p univ (fun w i => if E i w then 1 else 0)]
  apply p.mono
  intro w
  have hn (i : V) (_ : i ∈ univ) : (0:ℝ) ≤ if E i w then 1 else 0 := by split <;> norm_num
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    simpa only [ite_eq_left hi] using single_le_sum hn (mem_univ i)
  next => exact sum_nonneg hn

theorem mass_branch (p : History U) (q : History V)
    (E : U → Prop) (F : U × V → Prop) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ s, ¬ E s → mass q (fun z => F (s,z)) ≤ δ) :
    mass (branch p (fun _ => q)) F ≤ mass p E + δ := by
  unfold mass
  rw [branch_avg]
  refine le_trans ?_ (add_le_add le_rfl (p.const hd))
  rw [← History.add]
  apply p.mono
  intro s
  split
  · refine (q.mono (g := fun _ => 1) ?_).trans ((q.const zero_le_one).trans (by linarith))
    intro z
    split <;> norm_num
  next h =>
    rw [zero_add]
    refine (q.mono ?_).trans (hf s h)
    intro w
    by_cases hw : F (s,w) <;> simp [hw]

end Events

/-- Exponential moment for a sum of independent signs. -/
theorem signs_exp (x : Vec d) :
    (fair d).avg (fun s => Real.exp (x ⬝ᵥ signs s)) ≤ Real.exp (len2 x / 2) := by
  let g (i : Fin d) (b : Bool) := Real.exp (x i * if b then 1 else -1) / 2
  have h (s : Bits d) :
      (fair d).mass s * Real.exp (x ⬝ᵥ signs s) = ∏ i, g i (s i) := by
    simp only [fair, g, dotProduct, signs, Real.exp_sum, prod_mul_distrib, prod_const, inv_pow,
      card_univ, Fintype.card_fin, div_eq_inv_mul]
  simp only [History.avg, h]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) g, len2_sum, Finset.sum_div, Real.exp_sum]
  apply prod_le_prod₀
  · exact fun i _ => sum_nonneg fun b _ => by unfold g; positivity
  intro i _
  rw [Fintype.sum_bool]
  simpa [g, Real.cosh_eq, add_div] using Real.cosh_le_exp_half_sq (x i)

theorem signs_tail (x : Vec d) (hx : len2 x = 1) (L : ℕ) :
    mass (fair d) (fun s => 200 * L < (x ⬝ᵥ signs s)^2) ≤ 2 / (2:ℝ)^(100*L) := by
  let t := Real.sqrt (200*L)
  have ht : t^2 = 200*L := Real.sq_sqrt (by positivity)
  let f (s : Bits d) := Real.exp (t * (x ⬝ᵥ signs s)) + Real.exp (-t * (x ⬝ᵥ signs s))
  have hsub (s : Bits d) (h : 200 * L < (x ⬝ᵥ signs s)^2) :
      Real.exp (200*L) < f s := by
    let a := t * (x ⬝ᵥ signs s)
    have hc : 200 * L ≤ |a| := by
      apply le_of_sq_le_sq _ (abs_nonneg a)
      rw [sq_abs, show a = t * (x ⬝ᵥ signs s) from rfl, mul_pow t, ht, sq (200*_)]
      exact mul_le_mul_of_nonneg_left h.le (by positivity)
    unfold f
    rcases le_total 0 a with hpos|hneg
    · rw [abs_of_nonneg hpos] at hc
      exact lt_add_of_le_of_pos (Real.exp_le_exp.mpr hc) (Real.exp_pos _)
    · rw [abs_of_nonpos hneg, show -a = -t * (x ⬝ᵥ signs s) by unfold a; ring] at hc
      exact lt_add_of_pos_of_le (Real.exp_pos _) (Real.exp_le_exp.mpr hc)
  have hex (a : ℝ) (ha : a^2 = 200*L) :
      (fair d).avg (fun s => Real.exp (a * (x ⬝ᵥ signs s))) ≤ Real.exp (100*L) := by
    have hy : len2 (a • x) = a^2 * len2 x := by
      simp only [len2_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    have h := signs_exp (a • x)
    rw [hy, hx, ha, show 200 * (L:ℝ) * 1 / 2 = 100*L by ring] at h
    simpa only [smul_dotProduct, smul_eq_mul] using h
  have hav : (fair d).avg f ≤ 2 * Real.exp (100*L) := by
    unfold f
    rw [History.add, two_mul]
    exact add_le_add (hex t ht) (hex (-t) (by rw [neg_sq,ht]))
  refine (mass_mono (fair d) hsub).trans ?_
  rw [mass_filter]
  refine ((fair d).cap (Real.exp_pos _) (fun s => by unfold f; positivity)).trans ?_
  have hexp : (2:ℝ)^(100*L) ≤ Real.exp (100*L) := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) h (100*L)).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    push_cast
    rw [mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show 200 * (L:ℝ) = 100*L+100*L by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul hav hexp (by positivity) (by positivity)

def loss (L : ℕ) := 1 / (10^9 * (L:ℝ)^6)

theorem loss_nn (L : ℕ) : 0 ≤ loss L := by unfold loss; positivity

theorem exp_small (hL : 10 ≤ L) : (1/2:ℝ)^(10*L) * 2^L ≤ loss L := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hl : (L:ℝ) ≤ 2^L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hq : (10:ℝ)^9 ≤ 2^(3*L) := by
    refine le_trans (b := (2:ℝ)^30) (by norm_num) ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold loss
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hq (pow_le_pow_left₀ hp.le hl 6) (by positivity) (by positivity))
    (by positivity)) ?_
  rw [one_div, inv_pow, ← pow_mul, ← pow_add, mul_assoc, ← pow_add,
    show L + (3*L + L*6) = 10*L by omega, inv_mul_cancel₀ (by positivity)]

def frame (Q : Rect m k) (s : Bits (order m)) := spread m s * Q

theorem frame_entry (Q : Rect m k) (hQ : Qᵀ * Q = 1)
    (i : Fin (order m)) (j : Fin k) :
    ∃ x : Vec (order m), len2 x = 1 ∧ ∀ s, frame Q s i j = x ⬝ᵥ signs s := by
  let Y := extend (le_order m) * Q
  let W := walsh (Nat.clog 2 m)
  have hy : Yᵀ * Y = 1 := by
    unfold Y
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (extend _)ᵀ,
      extend_gram, Matrix.one_mul, hQ]
  refine ⟨fun a => W.H i a * Y a j, ?_, ?_⟩
  · have hj := congrArg (fun M : Mat k => M j j) hy
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ite_true] at hj
    rw [len2_sum]
    simp only [mul_pow, W.signs, one_mul]
    simp only [sq]
    exact hj
  · intro s
    rw [frame, spread, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_diagonal]
    unfold Y W
    ring

def spikes (Q : Rect m k) (L : ℕ) (s : Bits (order m)) :=
  ∃ ij : Fin (order m) × Fin k, 200 * L < (frame Q s ij.1 ij.2)^2

theorem spikes_mass (Q : Rect m k) (hQ : Qᵀ * Q = 1)
    (hk : k ≤ m) (hm : m ≤ 2^L) (hL : 10 ≤ L) :
    mass (fair (order m)) (spikes Q L) ≤ loss L := by
  let E (ij : Fin (order m) × Fin k) (s : Bits (order m)) :=
    200 * L < (frame Q s ij.1 ij.2)^2
  refine (mass_union (fair (order m)) E).trans ?_
  calc
    _ ≤ ∑ _ : Fin (order m) × Fin k, 2 / (2:ℝ)^(100*L) := by
      refine sum_le_sum fun ij _ => ?_
      obtain ⟨x,hx,he⟩ := frame_entry Q hQ ij.1 ij.2
      simp only [E,he]
      exact signs_tail x hx L
    _ ≤ _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul]
      have hd : (order m:ℝ) ≤ 2^L := by exact_mod_cast order_bound hm
      have he : (k:ℝ) ≤ 2^L := by exact_mod_cast hk.trans hm
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hd he (by positivity) (by positivity))
        (by positivity)).trans (le_trans ?_ (exp_small hL))
      rw [← mul_div_assoc, ← pow_add, ← pow_succ, one_div, inv_pow, inv_mul_eq_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem rows_small (Q : Rect m k) {s : Bits (order m)} (hs : ¬spikes Q L s)
    (i : Fin (order m)) : len2 (frame Q s i) ≤ 200 * L * k := by
  rw [len2_sum]
  calc
    _ ≤ ∑ _ : Fin k, (200:ℝ) * L := by
      exact sum_le_sum fun j _ => le_of_not_gt fun h => hs ⟨(i,j),h⟩
    _ = _ := by simp [mul_comm]

end KE01.FastEmbed
