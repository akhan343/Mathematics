import KE01.Base

/-! # Arithmetic support counts under adaptive row and column sampling

A finite weighted history can have total mass less than one. Missing mass
represents paths killed by a previous failure. Dropping paths is different
from renormalizing conditional on future success. -/
noncomputable section
open Finset
namespace KE01.Stack

/-- A finite measure of mass at most one. -/
structure History (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nn : ∀ w, 0 ≤ mass w
  total : ∑ w, mass w ≤ 1

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
variable {n : ℕ}

namespace History

def avg (p : History Ω) (f : Ω → ℝ) := ∑ w, p.mass w * f w

variable (p : History Ω)

theorem mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : p.avg f ≤ p.avg g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (p.nn w)

theorem const {a : ℝ} (h : 0 ≤ a) : p.avg (fun _ => a) ≤ a := by
  unfold avg
  rw [← Finset.sum_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right p.total h

theorem add (f g : Ω → ℝ) :
    p.avg (fun w => f w + g w) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem scale (a : ℝ) (f : Ω → ℝ) :
    p.avg (fun w => a * f w) = a * p.avg f := by
  unfold avg
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem exchange {ι : Type} (s : Finset ι) (f : Ω → ι → ℝ) :
    p.avg (fun w => ∑ i ∈ s, f w i) = ∑ i ∈ s, p.avg (fun w => f w i) := by
  simp only [avg, Finset.mul_sum]
  rw [sum_comm]

/-- Markov bound on the unnormalized mass lost on a size cap. -/
theorem cap {f : Ω → ℝ} {b : ℝ} (hb : 0 < b) (hf : ∀ w, 0 ≤ f w) :
    (∑ w with b < f w, p.mass w) ≤ p.avg f / b := by
  rw [le_div_iff₀ hb, sum_filter, Finset.sum_mul]
  refine sum_le_sum fun w _ => ?_
  split
  next h => exact mul_le_mul_of_nonneg_left h.le (p.nn _)
  next => rw [zero_mul]; exact mul_nonneg (p.nn _) (hf _)

/-- Extend each surviving history by a fresh draw and keep any subevent.
There is no assumption that the subevent is independent of that draw. -/
def extend (q : Ω → History Λ) (live : Ω → Λ → Bool) : History (Ω × Λ) where
  mass a := p.mass a.1 * ((q a.1).mass a.2 * if live a.1 a.2 then 1 else 0)
  nn := by
    intro a
    exact mul_nonneg (p.nn _) (mul_nonneg ((q _).nn _) (by split <;> norm_num))
  total := by
    rw [Fintype.sum_prod_type]
    refine le_trans (sum_le_sum (g := p.mass) ?_) p.total
    intro w _
    dsimp only
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (p.nn _) ?_
    refine le_trans (sum_le_sum (g := (q w).mass) ?_) (q w).total
    intro a _
    split <;> simp [(q w).nn a]

theorem extend_le (q : Ω → History Λ) (live : Ω → Λ → Bool)
    (f : Ω × Λ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (p.extend q live).avg f ≤ p.avg (fun w => (q w).avg fun a => f (w,a)) := by
  simp only [avg, extend, Fintype.sum_prod_type]
  refine sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  split
  · simp [mul_assoc]
  · simpa only [mul_zero, zero_mul] using
      mul_nonneg (p.nn w) (mul_nonneg ((q w).nn a) (hf (w,a)))

/-- First moment of a possibly stopped Bernoulli coordinate. -/
theorem marginal (q : Ω → History Λ) (live : Ω → Λ → Bool)
    {f : Ω × Λ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ w, 0 ≤ f w)
    (hb : ∀ w, (q w).avg (fun t => f (w,t)) ≤ a) :
    (p.extend q live).avg f ≤ a :=
  (p.extend_le q live f hf).trans ((p.mono hb).trans (p.const ha))

/-- Inverse probability weighting remains bounded even if paths are
removed after seeing the row. The raw marginal is the sampling probability. -/
theorem inverse_weight (q : Ω → History Λ) (live : Ω → Λ → Bool)
    {f : Ω × Λ → ℝ} {prob : Ω → ℝ} (hp : ∀ w, 0 < prob w)
    (hf : ∀ w, 0 ≤ f w)
    (hb : ∀ w, (q w).avg (fun t => f (w,t)) = prob w) :
    (p.extend q live).avg (fun a => (prob a.1)⁻¹ * f a) ≤ 1 := by
  apply p.marginal q live zero_le_one
  · exact fun w => mul_nonneg (inv_nonneg.mpr (hp _).le) (hf _)
  · intro w
    dsimp only
    rw [History.scale, hb, inv_mul_cancel₀ (hp w).ne']

/-- Expected squared length of one column of a sampled tail, given
inverse-weighted row indicators. -/
theorem sampled_column {w : Ω → Vec n} (hw : ∀ i, p.avg (fun a => w a i) ≤ 1)
    (x : Vec n) : p.avg (fun a => ∑ i, x i ^ 2 * w a i) ≤ len2 x := by
  rw [len2_sum, exchange]
  refine sum_le_sum fun i _ => ?_
  rw [scale]
  exact mul_le_of_le_one_right (sq_nonneg _) (hw i)

/-- Two components of the stack may have dependent row draws. -/
theorem sampled_pair {w z : Ω → Vec n}
    (hw : ∀ i, p.avg (fun a => w a i) ≤ 1)
    (hz : ∀ i, p.avg (fun a => z a i) ≤ 1)
    {x y : Vec n} {b : ℝ} (hx : len2 x ≤ 4*b) (hy : len2 y ≤ 4*b) :
    p.avg (fun a => (∑ i, x i ^ 2 * w a i) + ∑ i, y i ^ 2 * z a i) ≤ 8*b := by
  rw [add]
  linarith only [hx, hy, p.sampled_column hw x, p.sampled_column hz y]

end History

/-- Inclusion indicator for a coordinate. -/
def bit (z : Bool) : ℝ := if z then 1 else 0

theorem bit_nn (z : Bool) : 0 ≤ bit z := by cases z <;> norm_num [bit]
theorem bit_le (z : Bool) : bit z ≤ 1 := by cases z <;> norm_num [bit]

/-- Number of surviving coordinates of the input support. -/
def kept (s : Finset (Fin n × Fin n)) (r c : Fin n → Bool) : ℕ :=
  (s.filter fun i => r i.1 && c i.2).card

theorem kept_eq (s : Finset (Fin n × Fin n)) (r c : Fin n → Bool) :
    (kept s r c : ℝ) = ∑ i ∈ s, bit (r i.1) * bit (c i.2) := by
  unfold kept
  rw [← Finset.sum_boole]
  apply sum_congr rfl
  intro i _
  cases r i.1 <;> cases c i.2 <;> simp [bit]

/-- The same row draw may influence the conditional column probabilities.
Only the column marginal given its actual history is used in this identity. -/
theorem expected_kept (s : Finset (Fin n × Fin n)) (p : History Ω)
    (q : Ω → History Λ) (r : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool) :
    p.avg (fun w => (q w).avg fun a => (kept s (r w) (c w a) : ℝ)) =
    ∑ i ∈ s, p.avg (fun w => bit (r w i.1) * (q w).avg (fun a => bit (c w a i.2))) := by
  simp only [kept_eq, History.exchange, History.scale]

private theorem entry (p : History Ω) (r : Ω → Bool) (q d : Ω → ℝ)
    {a b t : ℝ} (hb : 0 ≤ b) (hd : ∀ w, 0 ≤ d w)
    (hr : p.avg (fun w => bit (r w)) ≤ a)
    (hq : ∀ w, q w ≤ b + d w) (ht : p.avg d ≤ t) :
    p.avg (fun w => bit (r w) * q w) ≤ b*a+t := by
  have h (w : Ω) : bit (r w) * q w ≤ b * bit (r w) + d w := by
    linarith only [mul_le_mul_of_nonneg_left (hq w) (bit_nn (r w)),
      mul_le_of_le_one_left (hd w) (bit_le (r w))]
  refine (p.mono h).trans ?_
  rw [History.add, History.scale]
  exact add_le_add (mul_le_mul_of_nonneg_left hr hb) ht

/-- Charging a product of leverage weights only once over a simple support. -/
theorem product_charge (s : Finset (Fin n × Fin n)) {μ ν : Vec n}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    (∑ i ∈ s, μ i.1 * ν i.2) ≤ (∑ i, μ i) * ∑ j, ν j := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => mul_nonneg (hμ i.1) (hν i.2))) ?_
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, le_refl]

/-- Expected support bound with explicit coefficients. Use a = C₃ h gₜ,
b = C₃ h (1/ρᵢ + floor), e = C₄ h gᵢ and t = C₄ h (8/ρᵢ + floor).
The last term d may depend arbitrarily on the row sample. -/
theorem support_bound (s : Finset (Fin n × Fin n)) (p : History Ω)
    (q : Ω → History Λ) (r : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool)
    {μ ν : Vec n} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hν₁ : ∀ j, ν j ≤ 1)
    {k : ℕ} (hm : ∑ i, μ i ≤ 3*(k:ℝ)) (hn : ∑ j, ν j ≤ 3*(k:ℝ))
    {a b e t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (d : Ω → Vec n) (hd : ∀ w j, 0 ≤ d w j)
    (hr : ∀ i, p.avg (fun w => bit (r w i)) ≤ a * μ i + b)
    (hq : ∀ w j, (q w).avg (fun z => bit (c w z j)) ≤ e * ν j + d w j)
    (ht : ∀ j, p.avg (fun w => d w j) ≤ t) :
    p.avg (fun w => (q w).avg fun z => (kept s (r w) (c w z) : ℝ)) ≤
      9*a*e*(k:ℝ)^2 + (b*e+t)*s.card := by
  rw [expected_kept]
  have hmass : (∑ i ∈ s, μ i.1 * ν i.2) ≤ 3*(k:ℝ) * (3*(k:ℝ)) :=
    (product_charge s hμ hν).trans
      (mul_le_mul hm hn (sum_nonneg (fun i _ => hν i)) (by positivity))
  calc
    _ ≤ ∑ i ∈ s, (a*e * (μ i.1 * ν i.2) + (b*e+t)) := by
      apply sum_le_sum
      intro i _
      refine (entry p (fun w => r w i.1)
        (fun w => (q w).avg (fun z => bit (c w z i.2))) (fun w => d w i.2)
        (mul_nonneg he (hν i.2)) (fun w => hd w i.2) (hr i.1)
        (fun w => hq w i.2) (ht i.2)).trans ?_
      linarith only [mul_le_of_le_one_right (mul_nonneg hb he) (hν₁ i.2)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hmass (mul_nonneg ha he)]

end KE01.Stack
