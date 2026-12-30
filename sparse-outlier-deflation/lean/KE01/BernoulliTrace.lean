import KE01.TracePower
import KE01.StackCount

/-! # Trace moments for independent Bernoulli row sampling

We pair outcomes differing at one coordinate. The odd-power trace increment
is estimated by a telescoping sum of rank-one perturbations. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
variable {m n : ℕ}

structure Rates (m : ℕ) where
  p : Vec m
  pos : ∀ i, 0 < p i
  le : ∀ i, p i ≤ 1

abbrev Bits (m : ℕ) := Fin m → Bool

namespace Rates
variable (r : Rates m)

def prob (i : Fin m) (b : Bool) := if b then r.p i else 1-r.p i

def law : Stack.History (Bits m) where
  mass z := ∏ i, r.prob i (z i)
  nn z := prod_nonneg fun i _ => by
    unfold prob
    split
    · exact (r.pos i).le
    · exact sub_nonneg.mpr (r.le i)
  total := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) r.prob]
    simp [prob]

theorem total : r.law.avg (fun _ => 1) = 1 := by
  simp only [Stack.History.avg, law, mul_one]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) r.prob]
  simp [prob]

def wt (z : Bits m) (i : Fin m) := if z i then (r.p i)⁻¹ else 0

def err (w : Fin m → Vec n) (z : Bits m) : Mat n :=
  ∑ i, (r.wt z i - 1) • vecMulVec (w i) (w i)

variable (w : Fin m → Vec n)

theorem symm (z : Bits m) : (r.err w z).IsHermitian := by
  unfold IsHermitian err
  simp [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]

def flip (i : Fin m) (z : Bits m) : Bits m :=
  fun j => if i = j then !(z j) else z j

theorem invol (i : Fin m) : Function.Involutive (flip i) := by
  intro z
  ext j
  by_cases h : i = j <;> simp [flip, h]

theorem flip_weight (z : Bits m) (i : Fin m) (hi : z i = true) :
    r.law.mass (flip i z) = r.law.mass z * ((r.p i)⁻¹ - 1) := by
  simp only [law]
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => r.prob j (z j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, r.prob j (flip i z j)) =
      ∏ j ∈ univ.erase i, r.prob j (z j) := by
    refine prod_congr rfl ?_
    intro j hj
    rw [show flip i z j = z j by simp [flip, (mem_erase.mp hj).1.symm]]
  rw [he, mul_assoc]
  congr 1
  simp [prob, flip, hi, mul_sub, (r.pos i).ne']

theorem flip_err (z : Bits m) (i : Fin m) (hi : z i = true) :
    r.err w z - r.err w (flip i z) = (r.p i)⁻¹ • vecMulVec (w i) (w i) := by
  unfold err
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [← sub_smul]
    simp [wt, flip, hi]
  · intro j _ hji
    simp [wt, flip, hji.symm]
  · simp

private theorem flip_pair (z : Bits m) (i : Fin m) (t : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hsmall : r.p i < 1 → (r.p i)⁻¹ * len2 (w i) ≤ a)
    (hi : z i = true) :
    let X := fun s => r.law.mass s * ((r.wt s i - 1) * q (r.err w s) (2*t+1) (w i))
    let Y := fun s => r.law.mass s * ((r.wt s i + 1) * q (r.err w s) (2*t) (w i))
    X z + X (flip i z) ≤ ((2*t+1:ℕ):ℝ) * a * (Y z + Y (flip i z)) := by
  dsimp only
  let x := r.law.mass z
  let y := r.law.mass (flip i z)
  have hy : y = x * ((r.p i)⁻¹ - 1) := r.flip_weight z i hi
  have hy' : 0 ≤ y := r.law.nn _
  have hx : 0 ≤ x := r.law.nn _
  have hp : 0 < (r.p i)⁻¹ := inv_pos.mpr (r.pos i)
  have wt₁ : r.wt z i = (r.p i)⁻¹ := by simp [wt, hi]
  have wt₀ : r.wt (flip i z) i = 0 := by simp [wt, flip, hi]
  rw [wt₁, wt₀, ← mul_assoc, ← hy]
  let A := r.err w z
  let B := r.err w (flip i z)
  have hu : 0 ≤ q A (2*t) (w i) := q_nonneg (r.symm w _) _ _
  have hv : 0 ≤ q B (2*t) (w i) := q_nonneg (r.symm w _) _ _
  change y * q A (2*t+1) (w i) + y * ((0-1)*q B (2*t+1) (w i)) ≤
      _ * (x * (((r.p i)⁻¹ + 1) * q A (2*t) (w i)) +
           y * ((0+1)*q B (2*t) (w i)))
  rw [zero_sub, neg_one_mul, mul_neg, ← sub_eq_add_neg, ← mul_sub, zero_add, one_mul]
  have hY : 0 ≤ x * (((r.p i)⁻¹ + 1) * q A (2*t) (w i)) + y * q B (2*t) (w i) :=
    by positivity
  rcases (r.le i).eq_or_lt with he|hlt
  · have hy0 : y = 0 := by rw [hy, he]; simp
    rw [hy0, zero_mul]
    positivity
  have hq := q_increment (r.symm w z) (r.symm w (flip i z)) hp.le (r.flip_err w z i hi) t
  have hq' : q A (2*t+1) (w i) - q B (2*t+1) (w i) ≤
      ((2*t+1:ℕ):ℝ) * a * (q A (2*t) (w i) + q B (2*t) (w i)) := by
    refine hq.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsmall hlt) (by positivity))
      (add_nonneg hu hv)
  refine (mul_le_mul_of_nonneg_left hq' hy').trans ?_
  rw [mul_left_comm, mul_add y]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
  rw [← mul_assoc x]
  apply mul_le_mul_of_nonneg_right _ hu
  rw [hy]
  exact mul_le_mul_of_nonneg_left (by linarith) hx

private theorem flip_avg (i : Fin m) (t : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hsmall : r.p i < 1 → (r.p i)⁻¹ * len2 (w i) ≤ a) :
    r.law.avg (fun z => (r.wt z i - 1) * q (r.err w z) (2*t+1) (w i)) ≤
    ((2*t+1:ℕ):ℝ) * a * r.law.avg (fun z => (r.wt z i + 1) * q (r.err w z) (2*t) (w i)) := by
  let X := fun z => r.law.mass z * ((r.wt z i - 1) * q (r.err w z) (2*t+1) (w i))
  let Y := fun z => r.law.mass z * ((r.wt z i + 1) * q (r.err w z) (2*t) (w i))
  let e := Function.Involutive.toPerm (flip i) (invol i)
  let v := ((2*t+1:ℕ):ℝ) * a
  have hp (z : Bits m) : X z + X (e z) ≤ v * (Y z + Y (e z)) := by
    by_cases h : z i = true
    · exact r.flip_pair w z i t ha hsmall h
    · have hh : flip i z i = true := by simp [flip, h]
      have h' : X (flip i z) + X (flip i (flip i z)) ≤
          v * (Y (flip i z) + Y (flip i (flip i z))) := r.flip_pair w _ i t ha hsmall hh
      rw [invol i z, add_comm, add_comm (Y _)] at h'
      exact h'
  have hu := sum_le_sum (s := univ) fun z _ => hp z
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, Equiv.sum_comp e X, Equiv.sum_comp e Y] at hu
  change (∑ z, X z) ≤ v * ∑ z, Y z
  linarith only [hu]

theorem tr_err (z : Bits m) (j : ℕ) :
    ((r.err w z)^(j+1)).trace =
    ∑ i, (r.wt z i - 1) * q (r.err w z) j (w i) := by
  rw [pow_succ']
  conv_lhs => arg 1; lhs; unfold err
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    rank_one_trace, q]

def moment (t : ℕ) := r.law.avg fun z => ((r.err w z)^(2*t)).trace

theorem moment_nonneg (t : ℕ) : 0 ≤ r.moment w t := by
  exact sum_nonneg (fun z _ => mul_nonneg (r.law.nn z) (tr_nonneg (r.symm w z) t))

theorem moment_zero : r.moment w 0 = n := by
  simp only [moment, mul_zero, pow_zero, trace_one, Fintype.card_fin]
  simpa only [r.total, mul_one] using r.law.scale (n:ℝ) (fun _ => 1)

theorem recurrence (hw : Contract w) (t : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ i, r.p i < 1 → (r.p i)⁻¹ * len2 (w i) ≤ a) :
    r.moment w (t+1) ≤ ((2*t+1:ℕ):ℝ) * a *
      (r.moment w (t+1) + 3 * r.moment w t) := by
  let V := ((2*t+1:ℕ):ℝ) * a
  have hv : 0 ≤ V := by unfold V; positivity
  let X := fun (z : Bits m) i => (r.wt z i - 1) * q (r.err w z) (2*t+1) (w i)
  let Y := fun (z : Bits m) i => (r.wt z i + 1) * q (r.err w z) (2*t) (w i)
  have hy (z : Bits m) : ∑ i, Y z i ≤
      ((r.err w z)^(2*(t+1))).trace + 3 * ((r.err w z)^(2*t)).trace := by
    have he : ∑ i, Y z i = ((r.err w z)^(2*t+1)).trace +
        2 * ∑ i, q (r.err w z) (2*t) (w i) := by
      rw [tr_err, Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold Y; ring
    rw [he]
    linarith only [tr_odd (r.symm w z) t, tr_nonneg (r.symm w z) t,
      tr_nonneg (r.symm w z) (t+1), frame hw (r.symm w z) t]
  have hx (z : Bits m) : ((r.err w z)^(2*(t+1))).trace = ∑ i, X z i := by
    rw [show 2*(t+1) = 2*t+1+1 by omega, tr_err]
  unfold moment
  simp only [hx]
  rw [Stack.History.exchange]
  refine (sum_le_sum (fun i _ => r.flip_avg w i t ha (hsmall i))).trans ?_
  change (∑ i, V * r.law.avg (fun z => Y z i)) ≤ V * _
  rw [← Finset.mul_sum, ← Stack.History.exchange]
  have hh := r.law.mono hy
  rw [Stack.History.add, Stack.History.scale] at hh
  simp only [hx, Stack.History.exchange] at hh
  rw [Stack.History.exchange]
  exact mul_le_mul_of_nonneg_left hh hv

theorem moment_le (hw : Contract w) {a : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ i, r.p i < 1 → (r.p i)⁻¹ * len2 (w i) ≤ a)
    {D : ℕ} (hD : 4 * D * a ≤ 1) (t : ℕ) (ht : t ≤ D) :
    r.moment w t ≤ (12 * D * a)^t * n := by
  induction t with
  | zero => simp [moment_zero]
  | succ t ih =>
    have he : ((2*t+1:ℕ):ℝ) * a ≤ 2 * D * a := by
      apply mul_le_mul_of_nonneg_right _ ha
      exact_mod_cast (show 2*t+1 ≤ 2*D by omega)
    have step := r.recurrence w hw t ha hsmall
    have hp := r.moment_nonneg w t
    have hq := r.moment_nonneg w (t+1)
    have hstep := step.trans (mul_le_mul_of_nonneg_right he (by positivity))
    have hlim := mul_le_mul_of_nonneg_right hD hq
    have hv : r.moment w (t+1) ≤ 12 * D * a * r.moment w t := by linarith only [hstep, hlim]
    rw [pow_succ', mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

theorem tail (hw : Contract w) {a : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ i, r.p i < 1 → (r.p i)⁻¹ * len2 (w i) ≤ a)
    {D : ℕ} (hD : 4 * D * a ≤ 1) :
    (∑ z with (1/2:ℝ)^(2*D) < ((r.err w z)^(2*D)).trace, r.law.mass z) ≤
       (48 * D * a)^D * n := by
  refine (r.law.cap (by positivity : 0 < (1/2:ℝ)^(2*D))
    (fun z => tr_nonneg (r.symm w z) D)).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (1/2:ℝ)^(2*D))]
  refine (r.moment_le w hw ha hsmall hD D le_rfl).trans ?_
  rw [mul_right_comm (((48:ℝ)*D*a)^D), pow_mul, ← mul_pow, show (48:ℝ)*D*a*(1/2)^2 = 12*D*a by ring]

end Rates
end KE01.TracePower
