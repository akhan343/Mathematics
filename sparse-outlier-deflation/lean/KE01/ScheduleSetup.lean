import KE01.ScheduleExecution

/-! Explicit classical dense construction of the terminal inverses. The
exponent in this file is three. No fast-multiplication assumption is used. -/

noncomputable section
open Matrix Finset KE01.Stack KE01.Recursive KE01.Power KE01.Switch
namespace KE01.Schedule

variable {n m r d k j J : ℕ} {A : Mat n} {ε κ η Y v X : ℝ}

/-- A dense shifted Gram, charged from zero in each inner product, then
one diagonal addition per column, then the verified mixed-column inverse. -/
def construct (U : Rect m r) (v : ℝ) : Work (Code r) :=
  let G := primal U v
  let K := Cubic.invert G
  ⟨Recursive.terminal K.val, 2*m*r^2 + r + K.ops⟩

theorem construct_spec (U : Rect m r) (hv : 0 < v) :
    (construct U v).val = Recursive.exact U v ∧
    (construct U v).ops = 2*m*r^2 + r + Cubic.inverseCost r := by
  obtain ⟨he,hc⟩ := Cubic.invert_correct (primal_pos U hv).isUnit
  simp only [construct, he, hc, Recursive.exact, and_self]

theorem construct_cost (U : Rect m r) (hv : 0 < v) (hm : m ≤ d) (hr : r ≤ d) :
    (construct U v).ops ≤ 15*d^3 := by
  rw [(construct_spec U hv).2]
  have hd : d ≤ d^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hd' : d^2 ≤ d^3 := by
    cases d with
    | zero => norm_num
    | succ d => exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  calc
    _ ≤ 2*d*d^2 + d + Cubic.inverseCost d :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (Nat.pow_le_pow_left hr _)) hr)
        (Cubic.inverseCost_mono hr)
    _ ≤ _ := by unfold Cubic.inverseCost Cubic.stepCost; linarith only [hd,hd']

/-- A terminal core after size testing. -/
structure Core where
  rows : ℕ
  cols : ℕ
  matrix : Rect rows cols
  ridge : ℝ
  positive : 0 < ridge

def Core.cost (c : Core) := (construct c.matrix c.ridge).ops

def Core.fits (c : Core) (L k : ℕ) :=
  c.rows ≤ capScale L * k ∧ c.cols ≤ capScale L * k

def coreSlots (cores : ℕ → Core) (p : ℕ) :=
  ∑ i ∈ range (p+1), (cores i).cost

theorem core_slots (cores : ℕ → Core) (p L : ℕ)
    (h : ∀ i ≤ p, (cores i).fits L k) :
    coreSlots cores p ≤ (p+1)*(15*(capScale L*k)^3) := by
  have bound (i) (hi : i ∈ range (p+1)) : (cores i).cost ≤ 15*(capScale L*k)^3 := by
    obtain ⟨hr,hc⟩ := h i (Nat.le_of_lt_succ (mem_range.mp hi))
    exact construct_cost _ (cores i).positive hr hc
  simpa only [coreSlots, sum_const, card_range, smul_eq_mul] using sum_le_sum bound

/-- The terminal sweep lengths Pⱼ can, in particular, be obtained from
ascent_spec. No cap is imposed on untested or rejected coordinates. -/
theorem all_core_slots (P : ℕ → ℕ) (cores : ℕ → ℕ → Core)
    (hX : ((J+1:ℕ):ℝ) ≤ X) (hL : ∀ j ≤ J, (budget n j ε:ℝ) ≤ X)
    (hP : ∀ j ≤ J, P j ≤ j)
    (h : ∀ j ≤ J, ∀ i ≤ P j, (cores j i).fits (budget n j ε) k) :
    (∑ j ∈ range (J+1), (coreSlots (cores j) (P j):ℝ)) ≤
      15 * (10:ℝ)^90 * X^32 * (k:ℝ)^3 := by
  have hx : 0 ≤ X := (Nat.cast_nonneg _).trans hX
  have hb (j) (hj : j ∈ range (J+1)) :
      (coreSlots (cores j) (P j):ℝ) ≤ X * (15 * (10^30 * X^10 * (k:ℝ))^3) := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hq : ((P j+1:ℕ):ℝ) ≤ X :=
      (Nat.cast_le.mpr (Nat.add_le_add_right ((hP j hj').trans hj') 1)).trans hX
    have hc : (capScale (budget n j ε):ℝ) = (10:ℝ)^30 * (budget n j ε:ℝ)^10 := by
      norm_num [capScale]
    have ha := Nat.cast_le (α:=ℝ) |>.mpr (core_slots (cores j) _ _ (h j hj'))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, hc, Nat.cast_ofNat] at ha
    refine ha.trans ?_
    have := hL j hj'
    gcongr
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hX (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- The measured field calls plus every separately supplied dense terminal
construction. Remaining setup (selection, value and index preparation and
the other terminal-level routines) is still additive and explicit. -/
theorem measured_with_cores (p : ℕ → Ladder n) (other : ℕ → ℕ) (b : Vec n)
    (z : ∀ j, CallTape (p j) (budget n j ε))
    (P : ℕ → ℕ) (cores : ℕ → ℕ → Core)
    (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det) (h : Normalized A)
    (he : 0 < ε) (he' : ε < 1/2) (hκ : 1 ≤ κ) (hη : 0 < η)
    (htail : sv A k ≤ κ * sv A (n-1)) (hJ : Reached A J)
    (hy : Fits (nnz A) k κ η Y) (hp : ∀ j ≤ J, Ready A (p j) k j ε)
    (hP : ∀ j ≤ J, P j ≤ j)
    (hc : ∀ j ≤ J, ∀ i ≤ P j, (cores j i).fits (budget n j ε) k) :
    let X := 13 * logScale A ε
    let setup := fun j => other j + coreSlots (cores j) (P j)
    (measuredTotal A p setup k J κ ε b z:ℝ) ≤
      (∑ j ∈ range (J+1), (other j:ℝ)) + 15 * (10:ℝ)^90 * X^32 * (k:ℝ)^3 +
      workCoefficient (ChainCost.delta η) * X^(logPower (ChainCost.delta η)+8) * Y := by
  intro Z setup
  have hz (j) (hj : j ≤ J) : (budget n j ε:ℝ) ≤ Z :=
    budget_log hkn hA h htail (fun i hi => hJ i (lt_of_lt_of_le hi hj)) he he'
  have hZ : ((J+1:ℕ):ℝ) ≤ Z := (Nat.cast_le.mpr
    (show J+1 ≤ budget n J ε by unfold budget; omega)).trans (hz J le_rfl)
  refine (measured_bound p setup b z hk hkn hA h he he' hκ hη htail hJ hy hp).trans ?_
  unfold setup
  simp only [Nat.cast_add, sum_add_distrib]
  exact add_le_add (add_le_add le_rfl (all_core_slots P cores hZ hz hP hc)) le_rfl

/-- Starting from an unnormalized matrix, charge both the field calls
and all supplied capped dense cores at the classical exponent. -/
theorem input_measured_with_cores (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (he : 0 < ε) (he' : ε < 1/2) (hκ : 1 ≤ κ) (hη : 0 < η)
    (htail : sv A k ≤ κ * sv A (n-1)) (hreg : κ ≤ (k:ℝ)^(3-7/3-η)) :
    ∃ a b, let c := |A a b|⁻¹
           0 < c ∧ Normalized (c • A) ∧ nnz (c • A) = nnz A ∧
           ∀ (p : ℕ → Ladder n) (other : ℕ → ℕ) (y : Vec n) (J : ℕ)
             (z : ∀ j, CallTape (p j) (budget n j ε)) (P : ℕ → ℕ)
             (cores : ℕ → ℕ → Core),
             Reached (c • A) J → (∀ j ≤ J, Ready (c • A) (p j) k j ε) →
             (∀ j ≤ J, P j ≤ j) →
             (∀ j ≤ J, ∀ i ≤ P j, (cores j i).fits (budget n j ε) k) →
             let Z := 13 * logScale A ε
             let setup := fun j => other j + coreSlots (cores j) (P j)
             (measuredTotal (c • A) p setup k J κ ε (c • y) z:ℝ) ≤
               (∑ j ∈ range (J+1), (other j:ℝ)) + 15 * (10:ℝ)^90 * Z^32 * (k:ℝ)^3 +
               workCoefficient (ChainCost.delta η) * Z^(logPower (ChainCost.delta η)+8) *
                 ((nnz A:ℝ)*κ + (k:ℝ)^3) := by
  obtain ⟨a,b,hc,hn,hdet,hsize,hsv,hcond⟩ := normalize hkn hA htail
  refine ⟨a,b,hc,hn,hsize,?_⟩
  intro p other y J z P cores hJ hp hP ht
  have hy : Fits (nnz (|A a b|⁻¹ • A)) k κ η ((nnz A:ℝ)*κ + (k:ℝ)^3) := by
    refine Or.inr ⟨3,hreg,?_⟩
    rw [hsize, Real.rpow_ofNat]
  have h := measured_with_cores p other (|A a b|⁻¹ • y) z P cores hk hkn hdet hn
    he he' hκ hη hsv hJ hy hp hP ht
  unfold logScale at h
  rw [hcond] at h
  exact h

end KE01.Schedule
