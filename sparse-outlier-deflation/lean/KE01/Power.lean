import KE01.StackProbe
import KE01.Uniform

/-! # Power test for the smallest singular scale

The test uses only applications of the scaled linear inverse approximation
and one final residual comparison. Eigenvectors occur only in the proof.
All probabilities below are finite sums over independent fair bits. -/

noncomputable section
open Matrix Finset
namespace KE01.Power

variable {n L m : ℕ} {A G Q P : Mat n} {s θ : ℝ}

/-- Relative order accuracy of a fixed symmetric approximate inverse. -/
def Accurate (G Q : Mat n) (θ : ℝ) : Prop :=
  Qᵀ = Q ∧ ∀ x, |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x))

/-- The certificate that allows the outer loop to advance. -/
def Pass (A : Mat n) (s : ℝ) (y : Vec n) : Prop :=
  y ≠ 0 ∧ len2 (A *ᵥ y) ≤ 4*s*len2 y

/-- One run from a sign vector, using m applications of P. -/
def run (P : Mat n) (m : ℕ) (z : Fin n → Bool) : Vec n :=
  P^m *ᵥ Stack.signs z

theorem pass_sound {y : Vec n} (h : Pass A s y) :
    sv A (n-1)^2 ≤ 4*s := by
  have hpos : 0 < len2 y := lt_of_le_of_ne (len2_nonneg _) fun e =>
    h.1 (dotProduct_self_eq_zero.mp e.symm)
  exact le_of_mul_le_mul_right ((min_bound A y).trans h.2) hpos

theorem next_scale {y : Vec n} (h : Pass A (4*s) y) {k : ℕ} {κ : ℝ}
    (htail : sv A k ≤ κ * sv A (n-1)) :
    sv A (n-1)^2 ≤ 16*s ∧ sv A k ^ 2 ≤ 16*κ^2*s := by
  have hb := pass_sound h
  have hs := pow_le_pow_left₀ (sv_nn _ _) htail 2
  rw [mul_pow] at hs
  constructor
  · linarith
  · linarith only [hs, mul_le_mul_of_nonneg_left hb (sq_nonneg κ)]

/-- Singular directions are witnesses in the analysis only. -/
theorem direction (A : Mat n) {a : ℕ} (ha : a < n) :
    ∃ x : Vec n, len2 x = 1 ∧ len2 (A *ᵥ x) = sv A a ^ 2 := by
  obtain ⟨U,V,h⟩ := coord_svd A
  let j : Fin n := ⟨a, ha⟩
  let e := (Pi.single j 1 : Vec n)
  refine ⟨(V : Mat n)ᵀ *ᵥ e, ?_, ?_⟩
  · have hv : (V : Mat n)ᵀᵀ * (V : Mat n)ᵀ = 1 := by
      rw [transpose_transpose, ortho]
    rw [orth_len hv]
    simp [e, len2_sum, Pi.single_apply]
  · conv_lhs => rw [h]
    rw [← mulVec_mulVec, mulVec_mulVec e (V : Mat n), ortho, one_mulVec, ← mulVec_mulVec,
      orth_len (ortho_t U)]
    unfold e
    rw [diagonal_mulVec_single]
    simp [len2_sum, Pi.single_apply, j]

theorem min_direction (A : Mat n) (hn : 0 < n) :
    ∃ x : Vec n, len2 x = 1 ∧ len2 (A *ᵥ x) = sv A (n-1)^2 :=
  direction A (by omega)

private theorem symmetric (hg : G.PosDef) (x y : Vec n) :
    x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  have h : Gᵀ = G := (isHermitian_iff_isSymm.mp hg.isHermitian).eq
  simpa only [h] using dotProduct_transpose_mulVec G x y

/-- A scaled variational lower bound for an inverse quadratic form. -/
theorem variational (hg : G.PosDef) (x y : Vec n) (c : ℝ) :
    2*c*(x ⬝ᵥ y) - y ⬝ᵥ (G *ᵥ y) ≤ c^2 * (x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
  let z := G⁻¹ *ᵥ x
  have hz : G *ᵥ z = x := by
    unfold z
    rw [mulVec_mulVec, mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hg.isUnit), one_mulVec]
  have hpos : 0 ≤ (c • z - y) ⬝ᵥ (G *ᵥ (c • z - y)) := by
    simpa using hg.posSemidef.dotProduct_mulVec_nonneg (c • z - y)
  rw [mulVec_sub, mulVec_smul, hz, sub_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, symmetric hg z y, hz,
    dotProduct_comm z x, dotProduct_comm y x] at hpos
  change _ ≤ c^2 * (x ⬝ᵥ z)
  simp only [smul_eq_mul] at hpos
  linarith only [hpos]

/-- The scaled approximation is positive definite under the working
accuracy and has the required two-sided quadratic bounds. -/
theorem scaled_bounds (hg : G.PosDef) (hs : 0 < s) (hq : Accurate G Q θ)
    (ht : θ ≤ 1/50) :
    (s • Q).PosDef ∧ ∀ x, 49/50*s*(x ⬝ᵥ (G⁻¹ *ᵥ x)) ≤ x ⬝ᵥ ((s • Q) *ᵥ x) ∧
      x ⬝ᵥ ((s • Q) *ᵥ x) ≤ 51/50*s*(x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
  have hb (x : Vec n) : 49/50 * (x ⬝ᵥ (G⁻¹ *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ 51/50 * (x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
    have hn : 0 ≤ x ⬝ᵥ (G⁻¹ *ᵥ x) := by
      simpa using hg.inv.posSemidef.dotProduct_mulVec_nonneg x
    have h := (hq.2 x).trans (mul_le_mul_of_nonneg_right ht hn)
    rw [sub_mulVec, dotProduct_sub] at h
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith
  constructor
  · apply PosDef.smul _ hs
    apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hq.1)
    intro x hx
    have hp : 0 < x ⬝ᵥ (G⁻¹ *ᵥ x) := by simpa using hg.inv.dotProduct_mulVec_pos hx
    simpa using lt_of_lt_of_le (by positivity) (hb x).1
  · intro x
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (hb x).1 hs.le]
    · linarith only [mul_le_mul_of_nonneg_left (hb x).2 hs.le]

/-- Transfer the upper comparison of P to its inverse. -/
theorem inv_transfer (hg : G.PosDef) (hp : P.PosDef) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ c * (x ⬝ᵥ (G⁻¹ *ᵥ x))) (y : Vec n) :
    y ⬝ᵥ (G *ᵥ y) ≤ c * (y ⬝ᵥ (P⁻¹ *ᵥ y)) := by
  have h := hb (G *ᵥ y)
  rw [mulVec_mulVec y G⁻¹ G, nonsing_inv_mul G ((isUnit_iff_isUnit_det G).mp hg.isUnit),
    one_mulVec, dotProduct_comm (G *ᵥ y) y] at h
  apply le_of_mul_le_mul_left _ hc
  linarith only [h, variational hp y (G *ᵥ y) c]

/-- Orthogonal eigenvector coordinates of a positive definite matrix. -/
def coeff (hp : P.PosDef) (x : Vec n) : Vec n :=
  (hp.isHermitian.eigenvectorUnitary : Mat n)ᵀ *ᵥ x

theorem coeff_dot (hp : P.PosDef) (x y : Vec n) :
    coeff hp x ⬝ᵥ coeff hp y = x ⬝ᵥ y := by
  unfold coeff
  rw [dotProduct_mulVec, vecMul_mulVec, transpose_transpose, ortho, vecMul_one]

theorem coeff_len (hp : P.PosDef) (x : Vec n) :
    ∑ i, (coeff hp x i)^2 = len2 x := by
  rw [← len2_sum]
  exact coeff_dot hp x x

theorem eigen_unit (hp : P.PosDef) (i : Fin n) :
    len2 (hp.isHermitian.eigenvectorBasis i).ofLp = 1 := by
  let U := hp.isHermitian.eigenvectorUnitary
  rw [← hp.isHermitian.eigenvectorUnitary_transpose_apply i]
  change ((U : Mat n)ᵀ * (U : Mat n)ᵀᵀ) i i = _
  rw [transpose_transpose, ortho_t, one_apply_eq]

theorem coeff_eq (hp : P.PosDef) (x : Vec n) (i : Fin n) :
    coeff hp x i = (hp.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ x := by
  rw [← hp.isHermitian.eigenvectorUnitary_transpose_apply i]
  rfl

theorem coeff_apply (hp : P.PosDef) (x : Vec n) (i : Fin n) :
    coeff hp (P *ᵥ x) i = hp.isHermitian.eigenvalues i * coeff hp x i := by
  rw [coeff_eq, coeff_eq, symmetric hp, hp.isHermitian.mulVec_eigenvectorBasis,
    dotProduct_smul, smul_eq_mul, dotProduct_comm]

theorem coeff_pow (hp : P.PosDef) (x : Vec n) (i : Fin n) (m : ℕ) :
    coeff hp (P^m *ᵥ x) i = hp.isHermitian.eigenvalues i ^ m * coeff hp x i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, coeff_apply, ih, pow_succ', mul_assoc]

/-- A sufficiently small last singular value forces a large eigenvalue
of the scaled approximation P. -/
theorem top_eigenvalue (hn : 0 < n) (hs : 0 < s)
    (hsmall : sv A (n-1)^2 ≤ s) (hp : P.PosDef)
    (hl : ∀ x, 49/50*s*(x ⬝ᵥ ((ridge A s)⁻¹ *ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x)) :
    ∃ i, 49/100 ≤ hp.isHermitian.eigenvalues i := by
  let G := ridge A s
  have hg : G.PosDef := shifted_gram_pos A hs
  obtain ⟨x,hx,ha⟩ := min_direction A hn
  have h₁ := variational hg x x (2*s)
  have h₂ : x ⬝ᵥ (G *ᵥ x) ≤ 2*s := by
    rw [show G = ridge A s from rfl, ridge_quad, hx, ha]
    linarith
  have h₃ : 1 ≤ 2*s*(x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
    apply le_of_mul_le_mul_left _ hs
    change x ⬝ᵥ x = 1 at hx
    rw [hx] at h₁
    linarith only [h₁,h₂]
  obtain ⟨i,_,hi⟩ := exists_max_image univ hp.isHermitian.eigenvalues
    ⟨⟨0,hn⟩, mem_univ _⟩
  have h₄ : x ⬝ᵥ (P *ᵥ x) ≤ hp.isHermitian.eigenvalues i := by
    rw [← coeff_dot hp, dotProduct]
    calc
      _ ≤ ∑ j, hp.isHermitian.eigenvalues i * (coeff hp x j)^2 := by
        apply sum_le_sum
        intro j hj
        rw [coeff_apply, mul_left_comm, ← sq]
        exact mul_le_mul_of_nonneg_right (hi j hj) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, coeff_len, hx, mul_one]
  exact ⟨i, le_trans (show 49/100 ≤ 49/50*s*(x ⬝ᵥ (G⁻¹ *ᵥ x)) by
    linarith only [h₃]) ((hl x).trans h₄)⟩

private theorem split_scalar {a x y z : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hy : y = a^m*z) (hx : a*x = y) :
    y*x ≤ 3*y^2 + 3*(1/3)^(2*m)*z^2 := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_left_comm a y, hx, ← sq]
  by_cases h : 1/3 ≤ a
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg y),
      (show (0:ℝ) ≤ a*(1/3)^(2*m)*z^2 by positivity)]
  · have hb : a^(2*m) ≤ 3*a*(1/3)^(2*m) := by
      obtain ⟨t,ht⟩ : ∃ t, 2*m = t+1 := ⟨2*m-1, by omega⟩
      rw [ht, pow_succ, pow_succ]
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha.le (le_of_not_ge h) t) ha.le]
    have he : y^2 = a^(2*m)*z^2 := by
      rw [hy, mul_pow, ← pow_mul, Nat.mul_comm m 2]
    linarith only [he, mul_le_mul_of_nonneg_right hb (sq_nonneg z),
      mul_nonneg ha.le (sq_nonneg y)]

/-- Split the spectrum at 1/3. The second term pays for the entire
low-eigenvalue part without any lower bound on the eigenvalues of P. -/
theorem spectral_split (hp : P.PosDef) (z : Vec n) (hm : 0 < m) :
    let y := P^m *ᵥ z
    y ⬝ᵥ (P⁻¹ *ᵥ y) ≤ 3*len2 y + 3*(1/3)^(2*m)*len2 z := by
  intro y
  have hy : P *ᵥ (P⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hp.isUnit), one_mulVec]
  rw [← coeff_dot hp, dotProduct, ← coeff_len hp y, ← coeff_len hp z, Finset.mul_sum,
    Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => split_scalar (hp.eigenvalues_pos i) hm (coeff_pow hp z i m) ?_
  rw [← coeff_apply, hy]

/-- Lower bound on the denominator in the Rayleigh quotient from one
coordinate with large eigenvalue and sufficient overlap. -/
theorem powered_overlap (hp : P.PosDef) {i : Fin n}
    (hi : 49/100 ≤ hp.isHermitian.eigenvalues i)
    {z : Vec n} (hz : 1/2 ≤ (coeff hp z i)^2) (m : ℕ) :
    (49/100)^(2*m)/2 ≤ len2 (P^m *ᵥ z) := by
  rw [← coeff_len hp]
  refine le_trans ?_ (single_le_sum (f := fun j => (coeff hp (P^m *ᵥ z) j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  rw [coeff_pow, mul_pow, ← pow_mul, Nat.mul_comm m 2]
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 49/100) hi (2*m))
      hz (by norm_num) (by positivity)

/-- The manuscript's numerical choice m = 10L suffices as soon as n ≤ 2^L. -/
theorem power_decay (hL : 1 ≤ L) (hn : n ≤ 2^L) :
    12 * (n:ℝ) * (1/3)^(2*(10*L)) ≤ (49/100)^(2*(10*L)) := by
  have hdim : (n:ℝ) ≤ 2^L := by exact_mod_cast hn
  have hc : 12*(n:ℝ) ≤ 2^(10*L) := by
    calc
      _ ≤ 2^4 * (2:ℝ)^L := mul_le_mul (by norm_num) hdim (by positivity) (by positivity)
      _ = (2:ℝ)^(4+L) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_mul _ 2 (10*L), pow_mul _ 2 (10*L)]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem sign_len (z : Fin n → Bool) : len2 (Stack.signs z) = n := by
  have h (i) : Stack.signs z i ^ 2 = 1 := by unfold Stack.signs; split <;> norm_num
  simp [len2_sum, h]

/-- On the overlap event the powered vector is nonzero and its inverse
Rayleigh quotient is at most 7/2. No eigengap is assumed. -/
theorem power_estimate (hp : P.PosDef) {i : Fin n}
    (hi : 49/100 ≤ hp.isHermitian.eigenvalues i) (hL : 1 ≤ L) (hn : n ≤ 2^L)
    {z : Fin n → Bool} (hz : 1/2 ≤ (coeff hp (Stack.signs z) i)^2) :
    let y := run P (10*L) z
    y ≠ 0 ∧ y ⬝ᵥ (P⁻¹ *ᵥ y) ≤ 7/2 * len2 y := by
  intro y
  have hb : (49/100)^(2*(10*L))/2 ≤ len2 y := powered_overlap hp hi hz _
  have hu : y ⬝ᵥ (P⁻¹ *ᵥ y) ≤ 3*len2 y + 3*(1/3)^(2*(10*L))*len2 (Stack.signs z) :=
    spectral_split hp (Stack.signs z) (by omega : 0 < 10*L)
  rw [sign_len] at hu
  constructor
  · have hpos : 0 < len2 y := lt_of_lt_of_le (by positivity) hb
    intro h
    simp [h,len2] at hpos
  · linarith only [hu,hb,power_decay hL hn]

/-- A single direction, fixed before drawing any signs, suffices to make
the exact Rayleigh comparison pass on its overlap event. -/
theorem power_direction (hn : 0 < n) (hs : 0 < s)
    (hsmall : sv A (n-1)^2 ≤ s) (hq : Accurate (ridge A s) Q θ) (ht : θ ≤ 1/50)
    (hL : 1 ≤ L) (hdim : n ≤ 2^L) :
    ∃ w : Vec n, len2 w = 1 ∧ ∀ z, 1/2 ≤ (w ⬝ᵥ Stack.signs z)^2 →
      Pass A s (run (s • Q) (10*L) z) := by
  have hg : (ridge A s).PosDef := shifted_gram_pos A hs
  obtain ⟨hp,hb⟩ := scaled_bounds hg hs hq ht
  obtain ⟨i,hi⟩ := top_eigenvalue hn hs hsmall hp (fun x => (hb x).1)
  refine ⟨(hp.isHermitian.eigenvectorBasis i).ofLp, eigen_unit hp i, fun z hz => ?_⟩
  rw [← coeff_eq hp] at hz
  obtain ⟨hy,he⟩ := power_estimate hp hi hL hdim hz
  let y := run (s • Q) (10*L) z
  have hh := inv_transfer hg hp (by positivity : 0 < 51/50*s) (fun x => (hb x).2) y
  rw [ridge_quad] at hh
  refine ⟨hy, ?_⟩
  change len2 (A *ᵥ y) ≤ 4*s*len2 y
  linarith only [hh, mul_le_mul_of_nonneg_left he hs.le,
    mul_nonneg hs.le (len2_nonneg y)]

open scoped Classical

/-- One uniformly random sign vector passes with probability at least 1/12. -/
theorem pass_probability (hn : 0 < n) (hs : 0 < s)
    (hsmall : sv A (n-1)^2 ≤ s) (hq : Accurate (ridge A s) Q θ) (ht : θ ≤ 1/50)
    (hL : 1 ≤ L) (hdim : n ≤ 2^L) :
    (1:ℝ)/12 ≤ ∑ z with Pass A s (run (s • Q) (10*L) z), (Stack.fair n).mass z := by
  obtain ⟨w,hw,hpass⟩ := power_direction hn hs hsmall hq ht hL hdim
  refine (Stack.fair_overlap w hw).trans <|
    sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (Stack.fair n).nn z)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, hpass z (mem_filter.mp hz).2⟩

/-- Product-law amplification. This permits any deterministic acceptance
test on a fresh sign vector. -/
theorem repeated_failure (good : (Fin n → Bool) → Prop) [DecidablePred good]
    (hg : (1:ℝ)/12 ≤ ∑ z with good z, (Stack.fair n).mass z) (r : ℕ) :
    (∑ z : Fin r → Fin n → Bool with (∀ j, ¬ good (z j)),
      (Stack.draws r n).mass z) ≤ (11/12)^r := by
  let f (z : Fin n → Bool) := if ¬ good z then (Stack.fair n).mass z else 0
  have hfn (z) : 0 ≤ f z := by unfold f; split; exact (Stack.fair n).nn z; exact le_rfl
  have hf : ∑ z, f z ≤ 11/12 := by
    have htot := (sum_filter_add_sum_filter_not univ good (Stack.fair n).mass).trans_le
      (Stack.fair n).total
    unfold f
    rw [← sum_filter]
    linarith only [htot,hg]
  have hprod : (∑ z, f z)^r = ∑ z : Fin r → Fin n → Bool, ∏ i, f (z i) := by
    simpa only [Finset.prod_const, card_fin] using
      Fintype.prod_sum (κ := fun _ : Fin r => Fin n → Bool) (fun _ z => f z)
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg (fun z _ => hfn z)) hf r)
  rw [hprod]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun z _ _ => prod_nonneg fun _ _ => hfn _))
  intro z hz
  have hh := (mem_filter.mp hz).2
  simp [f, hh, Stack.draws, Stack.fair]

theorem failure_decay (hL : 1 ≤ L) :
    ((11:ℝ)/12)^(1000*L) ≤ 1 / (10^8 * (L:ℝ)^6) := by
  have hd : (L:ℝ) ≤ 2^L := by exact_mod_cast (@Nat.lt_two_pow_self L).le
  have he : 10^8 * (L:ℝ)^6 ≤ 2^(27+L*6) := by
    rw [pow_add, pow_mul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hd 6)
      (by positivity) (by positivity)
  calc
    _ ≤ ((11:ℝ)/12)^(12*(27+L*6)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ ((1:ℝ)/2)^(27+L*6) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 1 / (2:ℝ)^(27+L*6) := by rw [div_pow, one_pow]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) he

/-- All trials miss the certificate precisely when no powered sign vector
y passes the exact Rayleigh check. -/
def Advance (A P : Mat n) (s : ℝ) (L : ℕ) (z : Fin (1000*L) → Fin n → Bool) : Prop :=
  ∃ j, Pass A s (run P (10*L) (z j))

theorem advance_sound {z : Fin (1000*L) → Fin n → Bool} (h : Advance A P s L z) :
    sv A (n-1)^2 ≤ 4*s := by
  obtain ⟨_,hy⟩ := h
  exact pass_sound hy

/-- When the least singular value squared is at most the trial scale,
the probability of failure to advance is at most 10⁻⁸ L⁻⁶. The supplied
inverse approximation is fixed before the independent draws. -/
theorem trial_failure (hn : 0 < n) (hs : 0 < s)
    (hsmall : sv A (n-1)^2 ≤ s) (hL : 1 ≤ L) (hdim : n ≤ 2^L)
    (hq : Accurate (ridge A s) Q (1 / 2^(200*L))) :
    (∑ z with ¬ Advance A (s • Q) s L z, (Stack.draws (1000*L) n).mass z) ≤
      1 / (10^8 * (L:ℝ)^6) := by
  have ht : (1:ℝ)/2^(200*L) ≤ 1/50 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (50:ℝ) ≤ 2^6)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp := pass_probability hn hs hsmall hq ht hL hdim
  have h := repeated_failure (fun z => Pass A s (run (s • Q) (10*L) z)) hp (1000*L)
  simpa only [Advance, not_exists] using h.trans (failure_decay hL)

/-! ## Normalization and pathwise trial bound -/

/-- The maximum entry magnitude is one. -/
def Normalized (A : Mat n) : Prop :=
  (∀ i j, |A i j| ≤ 1) ∧ ∃ i j, |A i j| = 1

theorem sv_scale {c : ℝ} (hc : 0 < c) (A : Mat n) {i : ℕ} (hi : i < n) :
    sv (c • A) i = c * sv A i := by
  obtain ⟨U,V,h⟩ := coord_svd A
  let d := fun j : Fin n => c * sv A j.val
  have hd : ∀ j, 0 ≤ d j := fun j => mul_nonneg hc.le (sv_nn A j)
  have hm : Antitone d :=
    fun _ _ h => mul_le_mul_of_nonneg_left (sv_mono A h) hc.le
  refine singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (c • A) d hd hm U V ?_ ⟨i,hi⟩
  change c • A = (U : Mat n) * diagonal (c • (fun j : Fin n => sv A j)) * (V : Mat n)
  rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← h]

theorem sv_pos (hn : 0 < n) (hA : IsUnit A.det) : 0 < sv A (n-1) := by
  obtain ⟨x,hx,he⟩ := min_direction A hn
  apply lt_of_le_of_ne (sv_nn _ _)
  intro h
  rw [← h, zero_pow (by decide : 2 ≠ 0)] at he
  have hz : A *ᵥ x = 0 := dotProduct_self_eq_zero.mp he
  have hw := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr hA)
    (hz.trans (mulVec_zero _).symm)
  simp [hw,len2] at hx

theorem scaled_residual (A : Mat n) (b x : Vec n) {c : ℝ} (hc : 0 < c) (ε : ℝ) :
    len2 ((c • A) *ᵥ x - c • b) ≤ ε^2 * len2 (c • b) ↔
    len2 (A *ᵥ x - b) ≤ ε^2 * len2 b := by
  have h (w : Vec n) : len2 (c • w) = c^2 * len2 w := by
    simp only [len2, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]
  rw [smul_mulVec, ← smul_sub, h, h, mul_left_comm (ε^2),
    mul_le_mul_iff_of_pos_left (by positivity)]

/-- Dividing by an entry of maximum magnitude preserves the support
cardinality, the singular tail promise, and the full condition ratio. -/
theorem normalize {k : ℕ} (hk : k < n) (hA : IsUnit A.det) {κ : ℝ}
    (htail : sv A k ≤ κ*sv A (n-1)) :
    ∃ i j, let c := |A i j|⁻¹
           0 < c ∧ Normalized (c • A) ∧ IsUnit (c • A).det ∧ nnz (c • A) = nnz A ∧
           sv (c • A) k ≤ κ*sv (c • A) (n-1) ∧
           sv (c • A) 0 / sv (c • A) (n-1) = sv A 0 / sv A (n-1) := by
  have hn : 0 < n := by omega
  obtain ⟨⟨i,j⟩,_,hh⟩ := exists_max_image univ (fun p : Fin n × Fin n => |A p.1 p.2|)
    ⟨(⟨0,hn⟩,⟨0,hn⟩), mem_univ _⟩
  have hb (a b : Fin n) : |A a b| ≤ |A i j| := hh (a,b) (mem_univ _)
  have hp : 0 < |A i j| := by
    by_contra! hl
    have hz (a b) : A a b = 0 := abs_nonpos_iff.mp ((hb a b).trans hl)
    let l : Fin n := ⟨0,hn⟩
    have hw : A *ᵥ Pi.single l 1 = 0 := by ext; simp [mulVec,dotProduct,hz]
    have he := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr hA)
      (hw.trans (mulVec_zero _).symm)
    simpa using congrFun he l
  let c := |A i j|⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  have he : c * |A i j| = 1 := inv_mul_cancel₀ hp.ne'
  refine ⟨i,j,hc,⟨?_,i,j,?_⟩,?_,?_,?_,?_⟩
  · intro a b
    change |c*A a b| ≤ _
    rw [abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hb a b) hc.le).trans_eq he
  · change |c*A i j| = _
    rw [abs_mul, abs_of_pos hc, he]
  · rw [det_smul]
    exact (isUnit_iff_ne_zero.mpr hc.ne').pow _ |>.mul hA
  · simp [nnz, rowWidth, hp.ne']
  · rw [sv_scale hc A hk, sv_scale hc A (by omega), mul_left_comm κ]
    exact mul_le_mul_of_nonneg_left htail hc.le
  · rw [sv_scale hc A hn, sv_scale hc A (by omega)]
    exact mul_div_mul_left _ _ hc.ne'

theorem max_bound (A : Mat n) (x : Vec n) :
    len2 (A *ᵥ x) ≤ sv A 0 ^ 2 * len2 x := by
  obtain ⟨U,V,h⟩ := coord_svd A
  conv_lhs => rw [h, ← mulVec_mulVec, ← mulVec_mulVec, orth_len (ortho_t U)]
  conv_rhs => rw [← orth_len (ortho_t V) x]
  rw [len2_sum, len2_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sv_nn _ _) (sv_mono A (Nat.zero_le i.val)) 2) (sq_nonneg _)

theorem normalized_bounds (h : Normalized A) : 1 ≤ sv A 0 ∧ sv A 0 ≤ n := by
  obtain ⟨hb,i,j,hij⟩ := h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  constructor
  · have hu := max_bound A (Pi.single j 1)
    have he : len2 (Pi.single j 1) = 1 := by simp [len2_sum, Pi.single_apply]
    rw [he, mul_one, len2_sum, mulVec_single_one] at hu
    have hlow : (A i j)^2 ≤ sv A 0 ^ 2 :=
      (single_le_sum (f := fun a => (A.col j a)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hu
    rw [← sq_abs, hij] at hlow
    exact (sq_le_sq₀ zero_le_one (sv_nn _ _)).mp hlow
  · obtain ⟨x,hx,he⟩ := direction A hn
    have hd : Thin A n := fun j => (card_le_univ _).trans_eq (Fintype.card_fin n)
    have hr (i : Fin n) : len2 (A i) ≤ (n:ℝ) := by
      rw [len2_sum]
      calc
        _ ≤ ∑ _j : Fin n, (1:ℝ)^2 := sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb i j) _
        _ = _ := by simp
    have hh := thin_bound hd (Nat.cast_nonneg n) hr x
    rw [he, hx, mul_one, ← sq] at hh
    exact (sq_le_sq₀ (sv_nn _ _) (Nat.cast_nonneg n)).mp hh

/-- Trial j uses n²/4ʲ. This definition is independent of the random path. -/
def scale (n j : ℕ) : ℝ := (n:ℝ)^2 / 4^j

theorem scale_pos (hn : 0 < n) (j : ℕ) : 0 < scale n j := by unfold scale; positivity

theorem scale_step (n j : ℕ) : 4 * scale n (j+1) = scale n j := by
  unfold scale
  field_simp
  ring

/-- Every earlier trial produced a passing vector. This predicate makes
no assumption about accuracy on any of those trials. -/
def Reached (A : Mat n) (j : ℕ) : Prop :=
  ∀ i < j, ∃ y, Pass A (scale n i) y

theorem reached_zero (A : Mat n) : Reached A 0 := by simp [Reached]

theorem reached_succ {j : ℕ} (hj : Reached A j) {z : Fin (1000*L) → Fin n → Bool}
    (h : Advance A P (scale n j) L z) : Reached A (j+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
  · exact hj i hl
  · obtain ⟨r,hr⟩ := h
    exact ⟨_,hr⟩

/-- Pathwise trial envelope, including paths on which earlier random
estimates were wrong. The logarithm is used only for the cost analysis. -/
theorem trial_bounds {j k : ℕ} {κ : ℝ} (hk : k < n) (hA : IsUnit A.det)
    (h : Normalized A) (htail : sv A k ≤ κ*sv A (n-1)) (hj : Reached A j) :
    sv A (n-1)^2 ≤ 16 * scale n j ∧
    sv A k ^ 2 ≤ 16*κ^2 * scale n j ∧
    (j:ℝ) ≤ Real.log (16*(n:ℝ)^2*(sv A 0 / sv A (n-1))^2) / Real.log 4 := by
  have hn : 0 < n := by omega
  obtain ⟨hl,hu⟩ := normalized_bounds h
  have ha : sv A (n-1)^2 ≤ 16 * scale n j := by
    cases j with
    | zero =>
      have hmin := (sv_mono A (Nat.zero_le (n-1))).trans hu
      simp only [scale, pow_zero, div_one]
      exact (pow_le_pow_left₀ (sv_nn _ _) hmin 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    | succ i =>
      obtain ⟨y,hy⟩ := hj i (by omega)
      rw [← scale_step] at hy
      exact (next_scale hy htail).1
  refine ⟨ha,?_,?_⟩
  · have hb := pow_le_pow_left₀ (sv_nn _ _) htail 2
    rw [mul_pow] at hb
    linarith only [hb, mul_le_mul_of_nonneg_left ha (sq_nonneg κ)]
  · have hp := sv_pos hn hA
    have hb : (4:ℝ)^j ≤ 16*(n:ℝ)^2*(sv A 0 / sv A (n-1))^2 := by
      unfold scale at ha
      rw [← mul_div_assoc] at ha
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      rw [mul_comm]
      refine ((le_div_iff₀ (by positivity)).mp ha).trans ?_
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<4)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) hb

/-- The same doubling count as the deterministic reference solver
computes the integer parameter in the randomized chain. -/
def budget (n j : ℕ) (ε : ℝ) : ℕ := 10+j+Cubic.doublings n ε

theorem budget_spec {ε : ℝ} (hn : 0 < n) (j : ℕ) (he : 0 < ε) (he' : ε < 1/2) :
    let L := budget n j ε
    1 ≤ L ∧ n ≤ 2^L ∧ (1:ℝ)/2^(200*L) ≤ ε ∧
    (L:ℝ) ≤ 11 + j + 2*Real.log (n/ε) := by
  let r := Cubic.doublings n ε
  let L := budget n j ε
  have hr : r ≤ L := by unfold r L budget; omega
  obtain ⟨h₁,h₂,_⟩ := Cubic.doubling_spec hn he he'
  refine ⟨by unfold budget; omega, ?_, ?_, ?_⟩
  · have hh : (n:ℝ) ≤ 2^L := by
      refine h₁.trans ((mul_le_of_le_one_right (by positivity) (show ε ≤ 1 by linarith)).trans ?_)
      exact pow_le_pow_right₀ (by norm_num) hr
    exact_mod_cast hh
  · rw [div_le_iff₀ (by positivity), mul_comm]
    have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact h₀.trans (h₁.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by unfold r L at hr; omega)) he.le))
  · unfold budget
    push_cast
    linarith

/-- On stopping at a valid scale, the comparison costs at most
1 + 16κ² before taking a square root in the polynomial iteration. -/
theorem final_sandwich (hs : 0 < s) (ha : s ≤ sv A (n-1)^2) (κ : ℝ) (x : Vec n) :
    let M := ridge A (16*κ^2*s)
    len2 (A *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) ∧
    x ⬝ᵥ (M *ᵥ x) ≤ (1+16*κ^2)*len2 (A *ᵥ x) := by
  intro M
  have hh := (mul_le_mul_of_nonneg_right ha (len2_nonneg x)).trans (min_bound A x)
  unfold M
  rw [ridge_quad]
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg (by positivity) (len2_nonneg x))
  · linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg κ)]

/-- A relative-order inverse of AᵀA suffices for the original Euclidean
residual with no factor of the condition number. The theorem concerns a
linear map Q, without asserting that the map has been constructed. -/
theorem final_residual (hA : IsUnit A.det) {ε : ℝ} (ht : 0 < θ) (he : θ ≤ ε)
    (hq : Accurate (Aᵀ * A) Q θ) (b : Vec n) :
    len2 (A *ᵥ (Q *ᵥ (Aᵀ *ᵥ b)) - b) ≤ ε^2 * len2 b := by
  let G := Aᵀ * A
  let u := Aᵀ *ᵥ b
  have hg : G.PosDef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self A
        (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr hA))
  have hi : A *ᵥ (G⁻¹ *ᵥ u) = b := by
    have htr : IsUnit Aᵀ.det := by rw [det_transpose]; exact hA
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det Aᵀ).mpr htr)
    rw [mulVec_mulVec _ Aᵀ, mulVec_mulVec _ (Aᵀ * A)]
    change (G * G⁻¹) *ᵥ u = u
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hg.isUnit), one_mulVec]
  let e := (Q-G⁻¹) *ᵥ u
  have hr : A *ᵥ (Q *ᵥ u) - b = A *ᵥ e := by
    unfold e
    rw [sub_mulVec, mulVec_sub, hi]
  have hb : u ⬝ᵥ (G⁻¹ *ᵥ u) = len2 b := by
    change (Aᵀ *ᵥ b) ⬝ᵥ (G⁻¹ *ᵥ u) = _
    rw [dotProduct_comm, dotProduct_transpose_mulVec, hi]
    rfl
  have hh : e ⬝ᵥ (G *ᵥ e) ≤ θ^2 * (u ⬝ᵥ (G⁻¹ *ᵥ u)) :=
    Stack.energy_error hg hq.1 ht hq.2 u
  rw [hb] at hh
  rw [hr]
  have heq : len2 (A *ᵥ e) = e ⬝ᵥ (G *ᵥ e) := by
    unfold G
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
    rfl
  exact heq.trans_le (hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ht.le he 2) (len2_nonneg b)))

/-! ## Finite union bound over adaptive trials

The per-event estimates here concern original mass, with all paths killed
at their first error. There is no independence hypothesis across events or
trials. An application must supply the event estimates for its own sampler. -/

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

private theorem union_le (p : Stack.History Ω) (s : Finset ℕ) (E : ℕ → Finset Ω) :
    ∑ a ∈ s.biUnion E, p.mass a ≤ ∑ i ∈ s, ∑ a ∈ E i, p.mass a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun a _ => p.nn a)

private def allowance (j : ℕ) : ℝ := 1 / (10^6 * (9+(j:ℝ)))

private theorem allowance_step {j L : ℕ} (h : 10+j ≤ L) :
    ((100*L:ℕ):ℝ) * (1 / (10^8*(L:ℝ)^6)) ≤ allowance j - allowance (j+1) := by
  have hh : 10+(j:ℝ) ≤ L := by exact_mod_cast h
  have hp : (1:ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL : (0:ℝ) < L := by linarith
  have hd : (9+(j:ℝ))*(10+j) ≤ (L:ℝ)^5 := by
    refine le_trans ?_ (pow_le_pow_right₀ hp (show 2 ≤ 5 by decide))
    rw [sq]
    exact mul_le_mul (by linarith) hh (by positivity) hL.le
  push_cast
  calc
    _ = 1 / (10^6*(L:ℝ)^5) := by field_simp; norm_num
    _ ≤ 1 / (10^6*((9+(j:ℝ))*(10+j))) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by
      unfold allowance
      push_cast
      field_simp
      ring

def badEvents (T : ℕ) (b : ℕ → ℕ) (E : ℕ → ℕ → Finset Ω) : Finset Ω :=
  (range T).biUnion fun j => (range (100*b j)).biUnion (E j)

/-- Aggregate at most 100L events per trial. The bound is uniform over
all finite trial horizons, including a pathwise deterministic upper bound. -/
theorem failure_union (p : Stack.History Ω) (T : ℕ) (b : ℕ → ℕ)
    (E : ℕ → ℕ → Finset Ω) (hb : ∀ j < T, 10+j ≤ b j)
    (he : ∀ j < T, ∀ i < 100*b j, (∑ a ∈ E j i, p.mass a) ≤ 1/(10^8*(b j:ℝ)^6)) :
    (∑ a ∈ badEvents T b E, p.mass a) ≤ 1 / 100 := by
  unfold badEvents
  refine (union_le p _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range T, (allowance j - allowance (j+1)) := by
      refine sum_le_sum fun j hj => (union_le p _ _).trans ?_
      have ht := mem_range.mp hj
      refine le_trans (sum_le_sum fun i hi => he j ht i (mem_range.mp hi)) ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      exact allowance_step (hb j ht)
    _ ≤ _ := by
      rw [sum_range_sub']
      exact (sub_le_self _ (show 0 ≤ allowance T by unfold allowance; positivity)).trans
        (by norm_num [allowance])

/-- Conversion from localized failure bounds to a 99 percent success
statement, conditional on complete coverage by the listed failure events. -/
theorem success_union (p : Stack.History Ω) (htotal : ∑ a, p.mass a = 1)
    (T : ℕ) (b : ℕ → ℕ) (E : ℕ → ℕ → Finset Ω) (hb : ∀ j < T, 10+j ≤ b j)
    (he : ∀ j < T, ∀ i < 100*b j, (∑ a ∈ E j i, p.mass a) ≤ 1/(10^8*(b j:ℝ)^6))
    (success : Finset Ω) (hcover : ∀ a, a ∉ badEvents T b E → a ∈ success) :
    (99:ℝ)/100 ≤ ∑ a ∈ success, p.mass a := by
  have h := sum_add_sum_compl (badEvents T b E) p.mass
  rw [htotal] at h
  have hs : (badEvents T b E)ᶜ ⊆ success := fun a ha => hcover a (mem_compl.mp ha)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun a _ _ => p.nn a)
  linarith only [h, failure_union p T b E hb he]

end KE01.Power
