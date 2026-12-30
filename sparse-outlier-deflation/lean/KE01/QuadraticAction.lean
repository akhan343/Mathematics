import KE01.PackedInput

/-! # Packed correction with an approximate inverse of the small system -/
noncomputable section
open Matrix Finset
namespace KE01.Quadratic
open Power Stack Radix
variable {n r L : ℕ} {u : ℝ}

def precision (L : ℕ) := 100000*L^2


private theorem bound_mono {a b : ℕ} (h : a ≤ b) : bound a ≤ bound b :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

private theorem approx_size {D H : Mat r} (hL : 1 ≤ L) (hH : Entry H (2*L))
    (hD : ∀ a b, |D a b - H a b| ≤ (bound (precision L))⁻¹) :
    Entry D (120*(2*L)^2) := by
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have he : (bound (precision L))⁻¹ ≤ bound (2*L) :=
    (inv_le_one_of_one_le₀ (bound_one _)).trans (bound_one _)
  intro i j
  calc
    |D i j| ≤ |D i j - H i j| + |H i j| := by simpa using abs_add_le (D i j - H i j) (H i j)
    _ ≤ bound (2*L) + bound (2*L) := add_le_add ((hD i j).trans he) (hH i j)
    _ = bound (2*L+1) := by rw [bound_add]; norm_num [bound, two_mul]; ring
    _ ≤ _ := bound_mono (by nlinarith)

private theorem matrix_error {D H : Mat r} (hr : r ≤ 2^(2*L))
    (hD : ∀ a b, |D a b - H a b| ≤ (bound (precision L))⁻¹)
    {b : Vec r} (hb : ∀ i, |b i| ≤ bound (120*L^2)) (i : Fin r) :
    |(D *ᵥ b - H *ᵥ b) i| ≤ (bound (10000*L^2))⁻¹ := by
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have hr' : (r : ℝ) ≤ bound (2*L) := by unfold bound; exact_mod_cast hr
  rw [← sub_mulVec]
  calc
    _ ≤ (r : ℝ) * ((bound (precision L))⁻¹ * bound (120*L^2)) := by
      apply Radix.sum_abs (v := fun j => (D-H) i j * b j)
      intro j
      rw [abs_mul,Matrix.sub_apply]
      exact mul_le_mul (hD i j) (hb j) (abs_nonneg _) (inv_pos.mpr (bound_pos _)).le
    _ ≤ bound (2*L) * ((bound (precision L))⁻¹ * bound (120*L^2)) :=
      mul_le_mul_of_nonneg_right hr' (mul_nonneg (inv_pos.mpr (bound_pos _)).le (bound_pos _).le)
    _ ≤ _ := by
      rw [mul_comm (bound (precision L))⁻¹,← mul_assoc,← div_eq_mul_inv,
        ← one_div (bound (10000*L^2)),div_le_div_iff₀ (bound_pos _) (bound_pos _),one_mul,
        ← bound_add,← bound_add]
      exact bound_mono (by unfold precision; omega)

private theorem vector_small {e : Vec r} (hL : 1 ≤ L) (hr : r ≤ 2^(2*L))
    (he : ∀ i, |e i| ≤ 2*(bound (10000*L^2))⁻¹) :
    len2 e ≤ ((bound (9000*L^2))⁻¹)^2 := by
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have hr' : (r : ℝ) ≤ bound (2*L) := by unfold bound; exact_mod_cast hr
  rw [len2_sum]
  calc
    _ ≤ ∑ _ : Fin r, (2*(bound (10000*L^2))⁻¹)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i) 2
    _ = (r : ℝ)*(2*(bound (10000*L^2))⁻¹)^2 := by simp
    _ ≤ bound (2*L)*(2*(bound (10000*L^2))⁻¹)^2 :=
      mul_le_mul_of_nonneg_right hr' (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc,inv_pow,inv_pow,← div_eq_mul_inv,← one_div (bound _^2),
        div_le_div_iff₀ (pow_pos (bound_pos _) _) (pow_pos (bound_pos _) _),one_mul]
      have sqb (z : ℕ) : bound z ^ 2 = bound (z*2) := (pow_mul _ _ _).symm
      rw [sqb,sqb,show (2:ℝ)^2 = bound 2 from rfl,← bound_add,← bound_add]
      exact bound_mono (by omega)

/-- Preparing an approximate small inverse at twice the scale leaves
room for both the entrywise error and the error of packed evaluation. -/
theorem packed_vector {D H : Mat r} (hL : 1 ≤ L) (hr : r ≤ 2^(2*L)) (hH : Entry H (2*L))
    (hD : ∀ a b, |D a b - H a b| ≤ (bound (precision L))⁻¹)
    {b : Vec r} (hb : ∀ i, |b i| ≤ bound (120*L^2)) :
    len2 ((act (2*L) r (prepare (2*L) D).val b).val - H *ᵥ b) ≤
      ((bound (9000*L^2))⁻¹)^2 := by
  have hr' : r ≤ 2^(2*(2*L)) := hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := act_spec (L := 2*L) (by omega) hr' hr' (approx_size hL hH hD)
  have he := (hs.2 b).2 (fun i => (hb i).trans
    (bound_mono (show 120*L^2 ≤ 120*(2*L)^2 by nlinarith)))
  have he' : (bound (9000*(2*L)^2))⁻¹ ≤ (bound (10000*L^2))⁻¹ :=
    (inv_le_inv₀ (bound_pos _) (bound_pos _)).mpr (bound_mono (by nlinarith))
  apply vector_small hL hr
  intro i
  rw [← sub_add_sub_cancel _ (D *ᵥ b),Pi.add_apply,two_mul (α:=ℝ)]
  exact (abs_add_le _ _).trans (add_le_add
    ((small_vector (inv_pos.mpr (bound_pos (9000*(2*L)^2))).le he i).trans he')
    (matrix_error hr hD hb i))

/-- Accuracy of a normalized packed correction, uniform in the right
hand side. The hypothesis is entrywise absolute error in the approximate
small inverse. No invertibility or symmetry is required of D. -/
theorem approx_action {C : Mat n} {R : PowerApply.Pair n r} {D : Mat r}
    (hL : 1 ≤ L) (hn : n ≤ 2^L) (hr : r ≤ 2^(2*L))
    (hu : 0 < u) (hi : u⁻¹ ≤ Radix.bound (2*L)) (hv : R.Valid)
    (hc : ∀ i j, |C i j| ≤ 1) (hR : Radix.Entry R.mat (4*L)) (x : Vec n) :
    let F := PowerApply.filter C R.mat u L
    let K := PowerApply.small C F u
    let P := PowerApply.preconditioner C F u
    let q := Radix.correction (2*L) (Radix.factor L C R u) (Radix.prepare (2*L) D).val u
    (∀ a b, |D a b - K⁻¹ a b| ≤ (Radix.bound (precision L))⁻¹) →
    len2 ((q x).val - P⁻¹ *ᵥ x) ≤ (1/(2:ℝ)^(1000*L))^2 * len2 x := by
  intro F K P q hD
  let J := factor L C R u
  have hj : Entry J.mat (50*L^2) := Y_bound hL hn hu hi hc hR
  have hk : Entry K⁻¹ (2*L) := fun i j => (small_entry C F hu i j).trans hi
  let b := J.matᵀ *ᵥ unitVec x
  let e := (act (2*L) r (prepare (2*L) D).val b).val - K⁻¹ *ᵥ b
  have he : len2 e ≤ ((bound (9000*L^2))⁻¹)^2 :=
    packed_vector hL hr hk hD (normalized_bound hL hn hj x)
  have ha := amplified hn hr hj hu hi e he
  have hP : P⁻¹ = Switch.changeSide J.mat u K⁻¹ := (PowerApply.woodbury C F hu).symm
  have hJ : J.Valid := (factor_spec L C hv u).1
  unfold q
  rw [hP,correction_diff hJ]
  let v := u⁻¹ • (J.mat *ᵥ e)
  have hs : len2 (-((Radix.peak x).val • v)) = (Radix.peak x).val^2 * len2 v := by
    simp only [len2_sum,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,neg_sq,mul_pow,Finset.mul_sum]
  rw [hs,mul_comm ((Radix.peak x).val^2),one_div]
  exact mul_le_mul ha (Radix.peak_spec x).2.2 (sq_nonneg _) (sq_nonneg _)

#print axioms packed_vector
#print axioms approx_action
end KE01.Quadratic
