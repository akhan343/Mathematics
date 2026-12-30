import KE01.FastEmbedDefs
import KE01.FastEmbedSigns

/-! # Trace and size control for constant-probability Bernoulli selection

The square root of the Walsh dimension appears only in the auxiliary
normalized frame used to prove concentration. -/
noncomputable section
open Matrix Finset
namespace KE01.FastEmbed
open Stack TracePower
variable {m d k t L : ℕ}

theorem rate_window (k : ℕ) (hd : 0 < d) (hu : d ≤ 2^L) (hL : 10 ≤ L) :
    min (d:ℝ) (target k L) ≤ rate d k L * d ∧
    rate d k L * d ≤ 4 * target k L := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have ht : 1 ≤ target k L := by
    unfold target
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL')) (by simp)
  have h₁ : (1/4:ℝ)^L ≤ target k L / d := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hD, one_mul]
    have h₂ : (d:ℝ) ≤ 2^L := by exact_mod_cast hu
    exact h₂.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) L).trans
      (le_mul_of_one_le_left (by positivity) ht))
  obtain ⟨hl,hr⟩ := rounded_window L _ h₁
  unfold rate
  constructor
  · rw [← div_le_iff₀ hD, ← min_div_div_right hD.le, div_self hD.ne']
    exact hl
  · rw [← le_div_iff₀ hD, mul_div_assoc]
    exact hr.trans (min_le_right _ _)

theorem mean_ge (k : ℕ) (hd : 0 < d) (hu : d ≤ 2^L) (hL : 10 ≤ L) :
    1 ≤ rate d k L * d := by
  refine le_trans ?_ (rate_window k hd hu hL).1
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  refine le_min (by exact_mod_cast (show 1 ≤ d by omega)) ?_
  unfold target
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL')) (by simp)

theorem mean_length (d k L : ℕ) :
    (rates d k L).law.avg (fun z => (selected z : ℝ)) = rate d k L * d := by
  simp only [selected_eq]
  rw [History.exchange _ univ (fun (z : Bits d) i => bit (z i))]
  simp only [Rates.marginal, rates, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm]

theorem overflow_mass (k : ℕ) (hm : m ≤ 2^L) (hL : 10 ≤ L) :
    mass (rates (order m) k L).law (fun z => ¬ selected z ≤ width m k L) ≤ loss L := by
  have hl : 0 < L := by omega
  have hcap : 0 < (limit k L : ℝ) := by unfold limit; positivity
  have hsub (z : Bits (order m)) (h : ¬ selected z ≤ width m k L) :
      (limit k L:ℝ) < (selected z:ℝ) := by
    have hsize : selected z ≤ order m := by
      unfold selected
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact_mod_cast lt_of_not_ge (fun hc => h (le_min hsize hc))
  refine (mass_mono _ hsub).trans ?_
  rw [mass_filter]
  refine (History.cap _ hcap (fun z => Nat.cast_nonneg _)).trans ?_
  rw [mean_length, div_le_iff₀ hcap]
  refine (rate_window k (order_pos m) (order_bound hm) hL).2.trans ?_
  unfold target loss limit
  push_cast
  field_simp
  nlinarith

def normalized (X : Rect d t) (i : Fin d) : Vec t := (Real.sqrt d)⁻¹ • X i

theorem normalized_len (X : Rect d t) (i : Fin d) :
    len2 (normalized X i) = (d:ℝ)⁻¹ * len2 (X i) := by
  simp only [normalized, len2_sum, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Finset.mul_sum]

theorem normalized_dot (X : Rect d t) (i : Fin d) (x : Vec t) :
    (normalized X i ⬝ᵥ x)^2 = (d:ℝ)⁻¹ * ((X *ᵥ x) i)^2 := by
  rw [normalized, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

theorem normalized_frame (X : Rect d t) (hd : 0 < d)
    (hx : ∀ x, len2 (X *ᵥ x) = d * len2 x) (x : Vec t) :
    ∑ i, (normalized X i ⬝ᵥ x)^2 = len2 x := by
  simp only [normalized_dot, ← Finset.mul_sum, ← len2_sum, hx]
  rw [inv_mul_cancel_left₀ (by positivity : (d:ℝ) ≠ 0)]

theorem normalized_small (X : Rect d t) (hd : 0 < d) (hu : d ≤ 2^L)
    (hL : 10 ≤ L) (hx : ∀ i, len2 (X i) ≤ 200 * L * k)
    (i : Fin d) (hi : (rates d k L).p i < 1) :
    ((rates d k L).p i)⁻¹ * len2 (normalized X i) ≤ 1/(1000*L) := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr : 0 < rate d k L := (rates d k L).pos i
  have hmin := (rate_window k hd hu hL).1
  have htarget : target k L ≤ rate d k L * d :=
    (min_le_iff.mp hmin).resolve_left (not_le_of_gt (mul_lt_of_lt_one_left hd' hi))
  change (rate d k L)⁻¹ * _ ≤ _
  rw [normalized_len, ← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity),
    ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (hx i) (by positivity)).trans (le_trans ?_ htarget)
  unfold target
  have h : 0 ≤ (L:ℝ)^2 * k := by positivity
  nlinarith [sq_nonneg (L:ℝ)]

def deviation (X : Rect d t) (k L : ℕ) (z : Bits d) : Prop :=
  (1/2:ℝ)^(2*(10*L)) < (((rates d k L).err (normalized X) z)^(2*(10*L))).trace

theorem deviation_mass (X : Rect d t) (hd : 0 < d) (hu : d ≤ 2^L)
    (ht : t ≤ 2^L) (hL : 10 ≤ L) (hx : ∀ i, len2 (X i) ≤ 200 * L * k)
    (hf : ∀ x, len2 (X *ᵥ x) = d * len2 x) :
    mass (rates d k L).law (deviation X k L) ≤ loss L := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hn : Contract (normalized X) := fun x => (normalized_frame X hd hf x).le
  have hd₁ : 4 * ((10*L:ℕ):ℝ) * (1/(1000*L)) ≤ 1 := by
    push_cast
    field_simp
    linarith
  have hd₂ : 48 * ((10*L:ℕ):ℝ) * (1/(1000*L)) ≤ 1/2 := by
    push_cast
    field_simp
    linarith
  unfold deviation
  rw [mass_filter]
  refine ((rates d k L).tail _ hn (by positivity : 0 ≤ 1/(1000*(L:ℝ)))
    (normalized_small X hd hu hL hx) hd₁).trans (le_trans ?_ (exp_small hL))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hd₂ _)
    (by exact_mod_cast ht) (by positivity) (by positivity)

/-- Rank-one expansion with the same convention as the ridge concentration
proof. The common scalar weight factors out of all sampled terms. -/
theorem weighted_error (r : Rates d) (w : Fin d → Vec t) (z : Bits d) (x : Vec t) :
    x ⬝ᵥ (r.err w z *ᵥ x) = ∑ i, (r.wt z i - 1) * (w i ⬝ᵥ x)^2 := by
  unfold Rates.err
  rw [sum_mulVec, dotProduct_sum]
  apply sum_congr rfl
  intro i _
  have he : vecMulVec (w i) (w i) *ᵥ x = (w i ⬝ᵥ x) • w i := by
    rw [vecMulVec_mulVec]
    ext j
    exact mul_comm _ _
  rw [smul_mulVec, he, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm x, sq]

theorem unscaled_error (X : Rect d t) (hd : 0 < d)
    (hf : ∀ x, len2 (X *ᵥ x) = d * len2 x)
    (k L : ℕ) (z : Bits d) (x : Vec t) :
    x ⬝ᵥ ((rates d k L).err (normalized X) z *ᵥ x) =
      (rate d k L * d)⁻¹ * (∑ i, if z i then ((X *ᵥ x) i)^2 else 0) - len2 x := by
  rw [weighted_error, ← normalized_frame X hd hf x, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [normalized_dot]
  cases he : z i <;> simp [Rates.wt, rates, he]
  ring

theorem keep_lower (X : Rect d t) (hd : 0 < d) (hu : d ≤ 2^L)
    (hL : 10 ≤ L) (hf : ∀ x, len2 (X *ᵥ x) = d * len2 x)
    (k : ℕ) (z : Bits d) (hz : ¬deviation X k L z) (x : Vec t) :
    len2 x / 2 ≤ ∑ i, if z i then ((X *ᵥ x) i)^2 else 0 := by
  have h := (abs_le.mp (control ((rates d k L).symm (normalized X) z)
    (by omega : 0 < 10*L) (le_of_not_gt hz) x)).1
  rw [unscaled_error X hd hf] at h
  have hr := mean_ge k hd hu hL
  have hp : 0 < rate d k L * d := by linarith
  refine (le_mul_of_one_le_left (div_nonneg (len2_nonneg x) (by norm_num : (0:ℝ) ≤ 2)) hr).trans ?_
  rw [← le_inv_mul_iff₀ hp]
  linarith

end KE01.FastEmbed
