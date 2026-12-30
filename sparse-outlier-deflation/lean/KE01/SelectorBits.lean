import KE01.SampleStep

/-! # Implementing the rounded product law by independent fair bits

A coordinate with inclusion probability 4^(-j) tests a word of 2j random
bits for equality with the zero word. Its nonzero multiplier is 2^j. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack

variable {m n L t : ℕ}

/-- The same recursion as rounded, retaining the exponent. -/
def depth : ℕ → ℝ → ℕ
  | 0, _ => 0
  | t+1, x => if x ≤ 1/4 then depth t (4*x) + 1 else 0

theorem depth_spec (t : ℕ) (x : ℝ) :
    depth t x ≤ t ∧ rounded t x = (1/4)^(depth t x) := by
  induction t generalizing x with
  | zero => simp [depth, rounded]
  | succ t ih =>
    rw [depth, rounded]
    split
    · obtain ⟨hn,he⟩ := ih (4*x)
      exact ⟨by omega, by rw [he, pow_succ]; ring⟩
    · simp

def keepWord {d : ℕ} (w : Bits d) : Bool := decide (w = fun _ => false)

theorem single_word (j : ℕ) (b : Bool) :
    (∑ w : Bits (2*j), if keepWord w = b then (fair (2*j)).mass w else 0) =
    if b then (1/4:ℝ)^j else 1 - (1/4:ℝ)^j := by
  have h : (∑ w : Bits (2*j), if keepWord w = true then (fair (2*j)).mass w else 0) =
      (1/4:ℝ)^j := by
    simp only [keepWord, decide_eq_true_eq, fair, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [pow_mul, ← inv_pow]
    norm_num
  cases b
  · have ht : (∑ w : Bits (2*j), (fair (2*j)).mass w) = 1 := by
      simpa only [History.avg, mul_one] using (fair_total (n := 2*j))
    rw [ite_eq_right (show false ≠ true by decide), eq_sub_iff_add_eq, ← h, ← ht, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    cases keepWord w <;> simp
  · exact h

abbrev Words (j : Fin m → ℕ) := ∀ i, Bits (2*j i)

def mask (j : Fin m → ℕ) (w : Words j) : Bits m := fun i => keepWord (w i)

def wordMass (j : Fin m → ℕ) (w : Words j) :=
  ∏ i, (fair (2*j i)).mass (w i)

theorem word_law (r : Rates m) (j : Fin m → ℕ)
    (hj : ∀ i, r.p i = (1/4)^j i) (z : Bits m) :
    (∑ w : Words j with mask j w = z, wordMass j w) = r.law.mass z := by
  let g := fun i (w : Bits (2*j i)) =>
    if keepWord w = z i then (fair (2*j i)).mass w else 0
  have h1 (i) : ∑ w, g i w = r.prob i (z i) := by
    rw [Rates.prob, hj]
    exact single_word _ _
  have h2 (w : Words j) :
      ∏ i, g i (w i) = if mask j w = z then wordMass j w else 0 := by
    split
    next he =>
      apply prod_congr rfl
      intro i _
      exact ite_eq_left (congrFun he i)
    next hn =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      apply prod_eq_zero (mem_univ i)
      exact ite_eq_right hi
  rw [sum_filter]
  have h := Fintype.prod_sum (κ := fun i => Bits (2*j i)) g
  simp only [h1,h2] at h
  exact h.symm

theorem exact_scale {p : ℝ} {j : ℕ} (hp : p = (1/4)^j) :
    Real.sqrt p⁻¹ = 2^j := by
  rw [hp, ← inv_pow, show ((1:ℝ)/4)⁻¹ = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul,
    Real.sqrt_sq (by positivity)]

def probeDepth (X : Rect m n) (Q : Mat n) (a g f : ℝ) (L t : ℕ)
    (s : Probes L (m+n)) (i : Fin m) : ℕ :=
  depth t (2 * (1000*L) * g * estimate X Q a i s + f)

/-- Each conditional product law in the two-stage experiment is the
pushforward of finitely many fair bits, with integer power-of-two weights. -/
theorem probe_bits (X : Rect m n) (Q : Mat n) (a g f : ℝ) (L t : ℕ)
    (s : Probes L (m+n)) :
    let r := probeRates X Q a g f L t s
    let j := probeDepth X Q a g f L t s
    (∑ i, 2 * j i) ≤ m * (2*t) ∧
    (∀ z, (∑ w : Words j with mask j w = z, wordMass j w) = r.law.mass z) ∧
    (∀ i, Real.sqrt (r.p i)⁻¹ = 2^j i) := by
  intro r j
  have h (i) : j i ≤ t ∧ r.p i = (1/4)^j i :=
    depth_spec t (2 * (1000*L) * g * estimate X Q a i s + f)
  refine ⟨?_,word_law r j (fun i => (h i).2),fun i => exact_scale (h i).2⟩
  calc
    _ ≤ ∑ _i : Fin m, 2*t := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i).1
    _ = _ := by simp

end KE01.TracePower
