import KE01.Outer

/-! # An adaptive solver with no good-sketch hypothesis
The recursion is well-founded by the Rayleigh test alone. The proof measure
uses the condition number, which is never supplied to a numerical routine. -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower
open Power Stack
variable {n j : ℕ}

inductive Run (n : ℕ) : Type 1
  | stop (result : Option (Vec n))
  | draw {Ω : Type} [Fintype Ω] (law : History Ω) (full : totalMass law = 1)
      (next : Ω → Run n)

namespace Run

def mean (f : Option (Vec n) → ℝ) : Run n → ℝ
  | stop y => f y
  | draw p _ next => p.avg (fun z => mean f (next z))

def mass (E : Option (Vec n) → Prop) := mean (fun z => Input.flag (E z))

theorem total (r : Run n) : r.mean (fun _ => 1) = 1 := by
  induction r with
  | stop => rfl
  | draw p h _ ih => simp only [mean, ih]; exact h

theorem complement (r : Run n) (E : Option (Vec n) → Prop) :
    r.mass E + r.mass (fun z => ¬E z) = 1 := by
  induction r with
  | stop y => by_cases h : E y <;> simp [mass, mean, Input.flag,h]
  | draw p h f ih =>
    unfold mass at *
    rw [mean, mean, ← History.add]
    simp only [ih]
    exact h

def Safe (P : Vec n → Prop) : Run n → Prop
  | stop y => ∀ x, y = some x → P x
  | draw _ _ next => ∀ z, Safe P (next z)

theorem correct_mass {P : Vec n → Prop} {r : Run n} (h : r.Safe P) :
    r.mass (fun z => ∃ x, z = some x ∧ P x) = r.mass (fun z => z ≠ none) := by
  induction r with
  | stop y =>
    cases y with
    | none => simp [mass,mean]
    | some x => simp [mass,mean, h x rfl]
  | draw p _ f ih =>
    unfold mass
    rw [mean,mean]
    exact congrArg p.avg (funext fun z => ih z (h z))

end Run

namespace Input
variable (d : Input n)

/-- A proof-only upper bound on the index of any reached trial. -/
def limit := ⌈Real.log (16*(n:ℝ)^2*(sv d.A 0 / sv d.A (n-1))^2) / Real.log 4⌉₊

theorem bounded (hj : Reached d.A j) : j ≤ d.limit := by
  exact Nat.cast_le (α:=ℝ) |>.mp ((trial_bounds d.hkn d.unit d.norm d.tail hj).2.2.trans
    (Nat.le_ceil _))

def loop (j : ℕ) (hj : Reached d.A j) : Run n :=
  .draw (d.law hj) (d.full hj) fun z =>
    if h : d.advance hj z then loop (j+1) (d.next hj z h)
    else .stop (d.accept hj z)
termination_by d.limit - j
decreasing_by have := d.bounded (d.next hj z (by assumption)); omega

theorem safe (j : ℕ) (hj : Reached d.A j) : (d.loop j hj).Safe d.Correct := by
  rw [loop,Run.Safe]
  intro z
  split
  next h => exact safe (j+1) (d.next hj z h)
  next => exact d.sound hj z
termination_by d.limit - j
decreasing_by have := d.bounded (d.next hj z (by assumption)); omega

theorem failure (j : ℕ) (hj : Reached d.A j) :
    (d.loop j hj).mass (fun z => z = none) ≤ risk j := by
  rw [loop,Run.mass,Run.mean]
  calc
    _ ≤ (d.law hj).avg (fun z => flag (d.rejected hj z) + risk (j+1)) := by
      apply History.mono
      intro z
      split
      next h =>
        exact (failure (j+1) (d.next hj z h)).trans
          (le_add_of_nonneg_left (by unfold flag; split <;> norm_num))
      next h =>
        rw [Run.mean, rejected, and_iff_right h]
        exact le_add_of_nonneg_right (by unfold risk; positivity)
    _ ≤ _ := by
      rw [History.add]
      exact (add_le_add (d.risk_bound hj)
        ((d.law hj).const (a:=risk (j+1)) (by unfold risk; positivity))).trans (by linarith)
termination_by d.limit - j
decreasing_by have := d.bounded (d.next hj z (by assumption)); omega

def solve := d.loop 0 (reached_zero d.A)

theorem randomized :
    d.solve.Safe d.Correct ∧ 99/100 ≤ d.solve.mass (fun z => ∃ x, z = some x ∧ d.Correct x) := by
  have h : d.solve.Safe d.Correct := d.safe 0 (reached_zero d.A)
  refine ⟨h, ?_⟩
  rw [Run.correct_mass h]
  have h₁ := d.failure 0 (reached_zero d.A)
  have h₂ := d.solve.complement (fun z => z = none)
  change d.solve.mass _ ≤ risk 0 at h₁
  norm_num [risk] at h₁
  linarith only [h₁,h₂]

end Input

/-- The maximum can equally be computed over the stored coordinates because
every absent position contributes zero. -/
def normalizer (A : Mat n) (hn : 0 < n) : ℝ :=
  (univ.sup' ⟨(⟨0,hn⟩,⟨0,hn⟩),mem_univ _⟩
    (fun z : Fin n × Fin n => |A z.1 z.2|))⁻¹

variable {A : Mat n} {k : ℕ} {κ ε : ℝ}
theorem normalizer_spec (hkn : k < n) (hA : IsUnit A.det)
    (htail : sv A k ≤ κ*sv A (n-1)) :
    let c := normalizer A (lt_of_le_of_lt (Nat.zero_le _) hkn)
    0 < c ∧ Normalized (c • A) ∧ IsUnit (c • A).det ∧ nnz (c • A) = nnz A ∧
    sv (c • A) k ≤ κ*sv (c • A) (n-1) ∧
    sv (c • A) 0 / sv (c • A) (n-1) = sv A 0 / sv A (n-1) := by
  have hn := lt_of_le_of_lt (Nat.zero_le _) hkn
  obtain ⟨i,j,h⟩ := normalize hkn hA htail
  have he : normalizer A hn = |A i j|⁻¹ := by
    unfold normalizer
    congr 1
    apply le_antisymm
    · refine sup'_le _ _ fun z _ => ?_
      have hv := h.2.1.1 z.1 z.2
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h.1, inv_mul_eq_div,
        div_le_one (inv_pos.mp h.1)] at hv
      exact hv
    · exact le_sup' (fun z : Fin n × Fin n => |A z.1 z.2|) (mem_univ (i,j))
  rw [he]
  exact h

def prepare (b : Vec n) (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    Input n :=
  let c := normalizer A (lt_of_le_of_lt (Nat.zero_le _) hkn)
  let h := normalizer_spec hkn hA htail
  ⟨c • A,c • b,k,κ,ε,hk,hkn,h.2.2.1,h.2.1,hκ,h.2.2.2.2.1,he,he'⟩

/-- Full adaptive probability and residual for the indicated solver, including
all sketch draws. Arithmetic bounds are separate theorems. -/
theorem sparse_success (b : Vec n) (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    let r := (prepare b hk hkn hA hκ htail he he').solve
    let P := fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b
    r.Safe P ∧ 99/100 ≤ r.mass (fun z => ∃ x, z = some x ∧ P x) := by
  let d := prepare b hk hkn hA hκ htail he he'
  intro r P
  have heq : d.Correct = P := funext fun x =>
    propext (scaled_residual A b x (normalizer_spec hkn hA htail).1 ε)
  rw [← heq]
  exact d.randomized

end KE01.TracePower
