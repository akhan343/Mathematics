import KE01.Power

/-! # A power test allowing nonlinear approximation errors

Each call is compared pointwise to the scaled inverse. Neither linearity
nor agreement of errors on different inputs is required. Only an exact
Rayleigh certificate can pass, including on inaccurate histories.
-/

noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.RobustPower
open Power

variable {n L m j : ℕ} {s : ℝ} {A : Mat n} {q : Vec n → Vec n}

/-- Error allowance for the scaled action at the current trial. -/
def Accurate (A : Mat n) (s : ℝ) (L : ℕ) (q : Vec n → Vec n) : Prop :=
  ∀ x, len2 (q x - s • ((ridge A s)⁻¹ *ᵥ x)) ≤ (1 / 2^(100*L) : ℝ)^2 * len2 x

/-- Value semantics of one test direction. -/
def run (q : Vec n → Vec n) (m : ℕ) (z : Fin n → Bool) :=
  q^[m] (Stack.signs z)

/-- Nonlinearly perturbed power iteration followed by a physical check. -/
def Advance (A : Mat n) (q : Vec n → Vec n) (s : ℝ) (L : ℕ)
    (z : Fin (1000*L) → Fin n → Bool) : Prop :=
  ∃ i, Pass A s (run q (10*L) (z i))

theorem advance_sound {z : Fin (1000*L) → Fin n → Bool}
    (h : Advance A q s L z) : sv A (n-1)^2 ≤ 4*s := by
  obtain ⟨_,hw⟩ := h
  exact pass_sound hw

theorem reached_succ (hj : Reached A j) {z : Fin (1000*L) → Fin n → Bool}
    (h : Advance A q (scale n j) L z) : Reached A (j+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ha|rfl
  · exact hj i ha
  · obtain ⟨_,hw⟩ := h
    exact ⟨_, hw⟩

/-- The unperturbed scaled inverse is a contraction. -/
theorem contract (A : Mat n) (hs : 0 < s) (x : Vec n) :
    len2 ((s • (ridge A s)⁻¹) *ᵥ x) ≤ len2 x := by
  let y := (s • (ridge A s)⁻¹) *ᵥ x
  have hg : (ridge A s).PosDef := shifted_gram_pos A hs
  have he : ridge A s *ᵥ y = s • x := by
    unfold y
    rw [smul_mulVec, mulVec_smul, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg.isUnit), one_mulVec]
  have hh := ridge_quad A s y
  rw [he, dotProduct_smul, smul_eq_mul] at hh
  have hv : 0 ≤ len2 x - y ⬝ᵥ x - y ⬝ᵥ x + len2 y := by
    have h := len2_nonneg (x-y)
    unfold len2 at *
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x y] at h
    linarith
  change len2 y ≤ len2 x
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh, mul_nonneg hs.le hv, len2_nonneg (A *ᵥ y)]

/-- A deliberately loose squared error recurrence. The number of calls
is only logarithmic so even an exponential factor is harmless. -/
theorem iteration_error (hs : 0 < s) (hq : Accurate A s L q)
    (x : Vec n) (m : ℕ) :
    len2 (q^[m] x) ≤ (16:ℝ)^m * len2 x ∧
    len2 (q^[m] x - (s • (ridge A s)⁻¹)^m *ᵥ x)
      ≤ (1 / 2^(100*L) : ℝ)^2 * ((16:ℝ)^m * len2 x) := by
  let P := s • (ridge A s)⁻¹
  let δ := (1 / 2^(100*L) : ℝ)^2
  have hd : δ ≤ 1 := pow_le_one₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans_eq (by norm_num))
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mulVec, sub_self, one_mul,
      le_refl, true_and]
    have h := len2_nonneg x
    simpa [len2] using mul_nonneg (sq_nonneg (1 / 2^(100*L) : ℝ)) h
  | succ m ih =>
    let y := q^[m] x
    let z := P^m *ᵥ x
    let a := (16:ℝ)^m * len2 x
    have ha : 0 ≤ a := mul_nonneg (by positivity) (len2_nonneg _)
    have h1 : len2 y ≤ a := ih.1
    have h2 : len2 (y-z) ≤ δ*a := ih.2
    have h3 : len2 (q y-P *ᵥ y) ≤ δ*a := by
      unfold P
      rw [smul_mulVec]
      exact (hq y).trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    have h4 : len2 (P *ᵥ y-P *ᵥ z) ≤ δ*a := by
      rw [← mulVec_sub]
      exact (contract A hs _).trans h2
    rw [Function.iterate_succ_apply', pow_succ' (s • _), ← mulVec_mulVec,
      pow_succ' (16:ℝ), mul_assoc (16:ℝ)]
    change len2 (q y) ≤ 16*a ∧ len2 (q y - P *ᵥ z) ≤ δ*(16*a)
    constructor
    · have hy : len2 (P *ᵥ y) ≤ a := (contract A hs y).trans h1
      linarith only [quasi_triangle (q y) (P *ᵥ y), h3, hy, ha,
        mul_le_mul_of_nonneg_right hd ha]
    · have ht := quasi_triangle (q y-P *ᵥ z) (P *ᵥ y-P *ᵥ z)
      rw [sub_sub_sub_cancel_right] at ht
      linarith only [ht, h3, h4, mul_nonneg (show 0 ≤ δ by unfold δ; positivity) ha]

private theorem exponent_room (hL : 1 ≤ L) (hj : j ≤ L) (hdim : n ≤ 2^L) :
    1000 * (4:ℝ)^j * ((1 / 2^(100*L) : ℝ)^2 * ((16:ℝ)^(10*L) * n))
      ≤ (49/100)^(2*(10*L))/2 := by
  have hd : (n:ℝ) ≤ 2^L := by exact_mod_cast hdim
  have hj' : (4:ℝ)^j ≤ 2^(2*L) := by
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj
  have hc : (1000:ℝ) ≤ 2^10 := by norm_num
  have hl : (1:ℝ)/2^(2*(2*(10*L))) ≤ (49/100)^(2*(10*L)) := by
    rw [pow_mul (2:ℝ) 2 (2*(10*L)), ← _root_.one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ 2^10 * (2:ℝ)^(2*L) * ((1/2^(100*L))^2 * ((16:ℝ)^(10*L) * 2^L)) := by
      gcongr
    _ ≤ (1 / (2:ℝ)^(2*(2*(10*L))))/2 := by
      rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul]
      rw [div_pow, one_pow, ← pow_mul]
      field_simp
      simp only [← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega
    _ ≤ _ := by gcongr

/-- Quantitative triangle inequality leaving slack at the factor four
threshold of the exact certificate. -/
private theorem slack (x y : Vec n) :
    len2 x ≤ 11/10 * len2 y + 11 * len2 (x-y) := by
  rw [len2_sum, len2_sum, len2_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  nlinarith [sq_nonneg (10 * x i - 11 * y i)]

theorem pass_transfer (hA : Normalized A) (hs : s = scale n j) (hpos : 0 < s)
    {x y : Vec n} (hy : y ≠ 0) (hc : len2 (A *ᵥ y) ≤ 3*s*len2 y)
    (he : 1000 * (4:ℝ)^j * len2 (x-y) ≤ len2 y) : Pass A s x := by
  have hp : 0 < len2 y := lt_of_le_of_ne (len2_nonneg _) fun h =>
    hy (dotProduct_self_eq_zero.mp h.symm)
  have h1 : 1000 * len2 (x-y) ≤ len2 y := by
    refine le_trans ?_ he
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))) (len2_nonneg _)
  have h2 : 1000 * len2 (A *ᵥ (x-y)) ≤ s*len2 y := by
    have hv := max_bound A (x-y)
    have hn := pow_le_pow_left₀ (sv_nn _ _) (normalized_bounds hA).2 2
    have hh := hv.trans (mul_le_mul_of_nonneg_right hn (len2_nonneg _))
    have hb := mul_le_mul_of_nonneg_left he hpos.le
    rw [show s * (1000 * 4^j * len2 (x-y)) = 1000 * ((n:ℝ)^2 * len2 (x-y)) by
      rw [hs, scale]; field_simp] at hb
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1000)).trans hb
  have hx : 89 * len2 y ≤ 100 * len2 x := by
    have hh := slack y x
    rw [len2_sub_comm y x] at hh
    linarith only [h1,hh,hp]
  constructor
  · intro h
    rw [h, show len2 (0 : Vec n) = 0 by simp [len2]] at hx
    linarith only [hx,hp]
  · have hh := slack (A *ᵥ x) (A *ᵥ y)
    rw [← mulVec_sub] at hh
    linarith only [hh, hc, h2, mul_le_mul_of_nonneg_left hx hpos.le, mul_pos hpos hp]

/-- The good direction is independent of all fresh signs and does not
depend on any property of the perturbed map beyond pointwise accuracy. -/
theorem power_direction (hn : 0 < n) (hA : Normalized A)
    (hsmall : sv A (n-1)^2 ≤ scale n j)
    (hL : 1 ≤ L) (hj : j ≤ L) (hdim : n ≤ 2^L)
    (hq : Accurate A (scale n j) L q) :
    ∃ w : Vec n, len2 w = 1 ∧ ∀ z, 1/2 ≤ (w ⬝ᵥ Stack.signs z)^2 →
      Pass A (scale n j) (run q (10*L) z) := by
  let s := scale n j
  have hs : 0 < s := scale_pos hn j
  have hg : (ridge A s).PosDef := shifted_gram_pos A hs
  have h0 : Power.Accurate (ridge A s) (ridge A s)⁻¹ 0 := by
    refine ⟨(isHermitian_iff_isSymm.mp hg.inv.isHermitian).eq, ?_⟩
    intro x
    simp
  obtain ⟨hp,hb⟩ := scaled_bounds hg hs h0 (by norm_num)
  obtain ⟨i,hi⟩ := top_eigenvalue hn hs hsmall hp (fun x => (hb x).1)
  refine ⟨(hp.isHermitian.eigenvectorBasis i).ofLp, eigen_unit hp i, fun z hz => ?_⟩
  rw [← coeff_eq hp] at hz
  obtain ⟨hy,he⟩ := power_estimate hp hi hL hdim hz
  let y := Power.run (s • (ridge A s)⁻¹) (10*L) z
  have hh := inv_transfer hg hp (by positivity : 0 < 51/50*s) (fun x => (hb x).2) y
  rw [ridge_quad] at hh
  refine pass_transfer hA rfl hs hy ?_ ?_
  · change len2 (A *ᵥ y) ≤ 3*s*len2 y
    linarith only [hh, mul_le_mul_of_nonneg_left he hs.le, mul_nonneg hs.le (len2_nonneg y)]
  · have h := (iteration_error hs hq (Stack.signs z) (10*L)).2
    rw [sign_len] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans <|
      (exponent_room hL hj hdim).trans (powered_overlap hp hi hz _)

theorem pass_probability (hn : 0 < n) (hA : Normalized A)
    (hsmall : sv A (n-1)^2 ≤ scale n j)
    (hL : 1 ≤ L) (hj : j ≤ L) (hdim : n ≤ 2^L)
    (hq : Accurate A (scale n j) L q) :
    (1:ℝ)/12 ≤ ∑ z with Pass A (scale n j) (run q (10*L) z), (Stack.fair n).mass z := by
  obtain ⟨w,hw,hpass⟩ := power_direction hn hA hsmall hL hj hdim hq
  refine (Stack.fair_overlap w hw).trans <|
    sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (Stack.fair n).nn z)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, hpass z (mem_filter.mp hz).2⟩

/-- The amplification bound is uniform in the pointwise accurate
nonlinear map fixed before the sign draws. -/
theorem trial_failure (hn : 0 < n) (hA : Normalized A)
    (hsmall : sv A (n-1)^2 ≤ scale n j)
    (hL : 1 ≤ L) (hj : j ≤ L) (hdim : n ≤ 2^L)
    (hq : Accurate A (scale n j) L q) :
    (∑ z with ¬ Advance A q (scale n j) L z, (Stack.draws (1000*L) n).mass z)
      ≤ 1 / (10^8 * (L:ℝ)^6) := by
  have hp := pass_probability hn hA hsmall hL hj hdim hq
  have h := repeated_failure (fun z => Pass A (scale n j) (run q (10*L) z)) hp (1000*L)
  simpa only [Advance, not_exists] using h.trans (failure_decay hL)

/-! ## Arithmetic kernels and exact comparisons

The supplied work function includes the multiplication by the shift.
As in the linear power test, the costed physical comparison uses one
sparse product, two scalar products from zero, and two multiplications.
The sign source is exactly the product of (1000 L) n fair bits.
-/

def powerKernel (f : Vec n → Work (Vec n)) (x : Vec n) : ℕ → Work (Vec n)
  | 0 => ⟨x,0⟩
  | m+1 =>
    let p := powerKernel f x m
    let y := f p.val
    ⟨y.val, p.ops + y.ops⟩

theorem power_val (f : Vec n → Work (Vec n)) (x : Vec n) (m : ℕ) :
    (powerKernel f x m).val = (fun y => (f y).val)^[m] x := by
  induction m with
  | zero => simp [powerKernel]
  | succ m ih =>
    rw [powerKernel, Function.iterate_succ_apply']
    simp only [ih]

theorem power_cost {f : Vec n → Work (Vec n)} {C : ℕ} (hf : ∀ y, (f y).ops ≤ C)
    (x : Vec n) (m : ℕ) : (powerKernel f x m).ops ≤ m*C := by
  induction m with
  | zero => simp [powerKernel]
  | succ m ih =>
    rw [powerKernel, Nat.succ_mul]
    exact Nat.add_le_add ih (hf _)

def oneTest (A : Mat n) (f : Vec n → Work (Vec n)) (s : ℝ) (L : ℕ)
    (z : Fin n → Bool) : Work Prop :=
  let y := powerKernel f (Stack.signs z) (10*L)
  let v := mv A y.val
  ⟨y.val ≠ 0 ∧ len2 v.val ≤ 4*s*len2 y.val, y.ops + (v.ops + 4*n + 2)⟩

theorem oneTest_val (A : Mat n) (f : Vec n → Work (Vec n)) (s : ℝ) (L : ℕ)
    (z : Fin n → Bool) :
    (oneTest A f s L z).val = Pass A s (run (fun x => (f x).val) (10*L) z) := by
  simp only [oneTest, mv_val, power_val, Pass, run]

theorem oneTest_cost (A : Mat n) {f : Vec n → Work (Vec n)} {C : ℕ}
    (hf : ∀ y, (f y).ops ≤ C) (s : ℝ) (L : ℕ) (z : Fin n → Bool) :
    (oneTest A f s L z).ops ≤ 10*L*C + (2*nnz A + 4*n + 2) := by
  simp only [oneTest, mv_ops]
  exact Nat.add_le_add_right (power_cost hf _ _) _

def test (A : Mat n) (f : Vec n → Work (Vec n)) (s : ℝ) (L : ℕ)
    (z : Fin (1000*L) → Fin n → Bool) : Work Prop :=
  let t := fun i => oneTest A f s L (z i)
  ⟨∃ i, (t i).val, ∑ i, (t i).ops⟩

theorem test_val (A : Mat n) (f : Vec n → Work (Vec n)) (s : ℝ) (L : ℕ)
    (z : Fin (1000*L) → Fin n → Bool) :
    (test A f s L z).val = Advance A (fun x => (f x).val) s L z := by
  simp only [test, oneTest_val, Advance]

theorem test_cost (A : Mat n) {f : Vec n → Work (Vec n)} {C : ℕ}
    (hf : ∀ y, (f y).ops ≤ C) (s : ℝ) (L : ℕ)
    (z : Fin (1000*L) → Fin n → Bool) :
    (test A f s L z).ops ≤ (1000*L)*(10*L*C + (2*nnz A + 4*n + 2)) := by
  have h := sum_le_sum (s := univ) fun i _ => oneTest_cost A hf s L (z i)
  rw [sum_const, card_fin, smul_eq_mul] at h
  exact h

/-- No accuracy or success-event hypothesis enters this implication. -/
theorem test_reached {f : Vec n → Work (Vec n)} {z : Fin (1000*L) → Fin n → Bool}
    (hj : Reached A j) (h : (test A f (scale n j) L z).val) :
    Reached A (j+1) := by
  rw [test_val] at h
  exact reached_succ hj h

theorem test_failure {f : Vec n → Work (Vec n)}
    (hn : 0 < n) (hA : Normalized A)
    (hsmall : sv A (n-1)^2 ≤ scale n j)
    (hL : 1 ≤ L) (hj : j ≤ L) (hdim : n ≤ 2^L)
    (hq : Accurate A (scale n j) L (fun y => (f y).val)) :
    (∑ z with ¬ (test A f (scale n j) L z).val, (Stack.draws (1000*L) n).mass z)
      ≤ 1 / (10^8 * (L:ℝ)^6) := by
  simp only [test_val]
  exact trial_failure hn hA hsmall hL hj hdim hq

/-- The concrete budget supplies all log and scale inequalities needed
by the trial. Conditioning on any history fixing f is legitimate. -/
theorem budget_failure {f : Vec n → Work (Vec n)} {ε : ℝ}
    (hn : 0 < n) (hA : Normalized A)
    (hsmall : sv A (n-1)^2 ≤ scale n j) (hlo : 0 < ε) (hhi : ε < 1/2)
    (hq : Accurate A (scale n j) (budget n j ε) (fun y => (f y).val)) :
    let L := budget n j ε
    (∑ z with ¬ (test A f (scale n j) L z).val, (Stack.draws (1000*L) n).mass z)
      ≤ 1 / (10^8 * (L:ℝ)^6) := by
  obtain ⟨hL,hdim,-⟩ := budget_spec hn j hlo hhi
  exact test_failure hn hA hsmall hL (by unfold budget; omega) hdim hq

end KE01.RobustPower

namespace KE01.RobustPower

variable {n L : ℕ} {s : ℝ} {A : Mat n}

/-- Include the shift multiplication when given an unscaled solve. -/
def scaled (s : ℝ) (f : Vec n → Work (Vec n)) (x : Vec n) : Work (Vec n) :=
  let y := f x
  ⟨s • y.val, y.ops + n⟩

theorem scaled_cost {f : Vec n → Work (Vec n)} {C : ℕ}
    (hf : ∀ x, (f x).ops ≤ C) (s : ℝ) (x : Vec n) :
    (scaled s f x).ops ≤ C+n := Nat.add_le_add_right (hf _) _

/-- Bridge from the stronger 200L shifted-solve accuracy to the
pointwise allowance used by the perturbed power recurrence. -/
theorem scaled_accurate {f : Vec n → Work (Vec n)}
    (hf : ∀ x, len2 (s • (f x).val - s • ((Aᵀ*A + s • (1:Mat n))⁻¹ *ᵥ x)) ≤
      (1/2^(200*L))^2*len2 x) :
    Accurate A s L (fun x => (scaled s f x).val) := by
  intro x
  rw [ridge, add_comm]
  refine (hf x).trans (mul_le_mul_of_nonneg_right ?_ (len2_nonneg _))
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) <|
      pow_le_pow_right₀ (by norm_num) (by omega)) _

end KE01.RobustPower
