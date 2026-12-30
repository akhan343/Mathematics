import KE01.Refine

/-! # Applying the refinement without forming auxiliary matrices

A rolling state holds two numerator vectors and two scalar denominators.
Its initialization charges 2/(b-a) and w(0), including operations on zeros.
An update charges two applications, three vector scalings, three vector
additions or subtractions and eleven scalar slots. The final successor
state is computed as well, giving a uniform cost bound even for m = 0.
As in KE01.Kernel, the Work fields describe exact real arithmetic slots. -/

noncomputable section
open Matrix Finset
namespace KE01.Refine
variable {n m L : ℕ} {a b : ℝ}

structure Roll (n : ℕ) where
  x : Vec n
  y : Vec n
  d : ℝ
  e : ℝ

def roll (g q : Vec n → Work (Vec n)) (a b : ℝ) (v : Vec n) : ℕ → Work (Roll n)
  | 0 => ⟨⟨0, (2/(b-a)) • v, 1, w a b 0⟩, n+7⟩
  | m+1 =>
    let prev := roll g q a b v m
    let u := g prev.val.y
    let r := q u.val
    let c := 2*w a b 0
    let t := 4/(b-a)
    let z := c • prev.val.y - t • r.val + (t*prev.val.e) • v - prev.val.x
    let f := c*prev.val.e - prev.val.d
    ⟨⟨prev.val.y,z,prev.val.e,f⟩, prev.ops + u.ops + r.ops + 6*n + 11⟩

def kernel (g q : Vec n → Work (Vec n)) (a b : ℝ) (m : ℕ) (x : Vec n) : Work (Vec n) :=
  let v := q x
  if a = b then ⟨a⁻¹ • v.val, v.ops + n + 1⟩
  else
    let r := roll g q a b v.val m
    ⟨r.val.d⁻¹ • r.val.x, v.ops + r.ops + n + 1⟩

variable {G Q : Mat n} {g q : Vec n → Work (Vec n)} {cg cq : ℕ}

/-- Even arbitrary values returned by the two callbacks cannot change
the denominator in the final step. -/
theorem roll_den (g q : Vec n → Work (Vec n)) (a b : ℝ) (v : Vec n) (m : ℕ) :
    let r := (roll g q a b v m).val
    r.d = den a b m ∧ r.e = den a b (m+1) := by
  induction m with
  | zero => simp [roll,den]
  | succ m ih =>
    obtain ⟨h₁,h₂⟩ := ih
    rw [roll]
    exact ⟨h₂, by simp only [h₁,h₂,den,value_step]⟩

/-- Every divisor of the refinement loop is positive in the active branch. -/
theorem divisors (ha : 0 < a) (hab : a ≤ b)
    (g q : Vec n → Work (Vec n)) (v : Vec n) (m : ℕ) :
    0 < a ∧ (a ≠ b → 0 < b-a ∧ 0 < (roll g q a b v m).val.d) := by
  refine ⟨ha,fun h => ?_⟩
  have ht := lt_of_le_of_ne hab h
  rw [(roll_den g q a b v m).1]
  exact ⟨sub_pos.mpr ht,den_pos ha ht m⟩

theorem roll_spec (hg : ∀ y, (g y).val = G *ᵥ y)
    (hq : ∀ y, (q y).val = Q *ᵥ y) (a b : ℝ) (x : Vec n) (m : ℕ) :
    let r := (roll g q a b (Q *ᵥ x) m).val
    r.x = num G Q a b m *ᵥ x ∧ r.y = num G Q a b (m+1) *ᵥ x := by
  induction m with
  | zero => simp [roll, num, smul_mulVec]
  | succ m ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have he := (roll_den g q a b (Q *ᵥ x) m).2
    rw [roll]
    refine ⟨h₂, ?_⟩
    rw [num]
    simp only [h₁,h₂,he,hg,hq,sub_mulVec,add_mulVec,smul_mulVec,← mulVec_mulVec]

theorem kernel_spec (ha : 0 < a) (hab : a ≤ b) (hg : ∀ y, (g y).val = G *ᵥ y)
    (hq : ∀ y, (q y).val = Q *ᵥ y) (x : Vec n) :
    (kernel g q a b m x).val = op G Q a b m *ᵥ x := by
  have hs := divisors ha hab g q (Q *ᵥ x) m
  unfold kernel op
  dsimp only
  split
  · rw [smul_mulVec, hq]
  next h =>
    have hd := (hs.2 h).2
    rw [smul_mulVec, hq, (roll_den g q a b (Q *ᵥ x) m).1, (roll_spec hg hq a b x m).1]

theorem roll_cost (hg : ∀ y, (g y).ops ≤ cg) (hq : ∀ y, (q y).ops ≤ cq)
    (a b : ℝ) (v : Vec n) (m : ℕ) :
    (roll g q a b v m).ops ≤ n+7 + m*(cg+cq+6*n+11) := by
  induction m with
  | zero => simp [roll]
  | succ m ih =>
    have h₁ := hg (roll g q a b v m).val.y
    have h₂ := hq (g (roll g q a b v m).val.y).val
    rw [Nat.succ_mul m, roll]
    dsimp only
    omega

/-- Includes the use of q on the input, every use of g and q in the
recurrence, and final division by the normalizing scalar. -/
theorem kernel_cost (hg : ∀ y, (g y).ops ≤ cg) (hq : ∀ y, (q y).ops ≤ cq) (x : Vec n) :
    (kernel g q a b m x).ops ≤ (m+1)*(cg+cq+16*n+32) := by
  have h₀ := hq x
  have h₁ := roll_cost hg hq a b (q x).val m
  have h₂ : m*(cg+cq+6*n+11) ≤ m*(cg+cq+16*n+32) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.succ_mul]
  unfold kernel
  dsimp only
  split <;> dsimp only <;> omega

/-- A comparison with a one-sided shift ratio g incurs a square root
of g in the number of callback pairs. -/
theorem comparison_degree {c g : ℝ} (hc : 1 ≤ c) (hg : 1 ≤ g) (L : ℕ) :
    (degree (1/(2*c*g)) (2*c) L : ℝ) ≤ 800*(L:ℝ)*c*Real.sqrt g := by
  obtain ⟨ha,hab⟩ := endpoints hc hg
  have hc' : 0 < c := by linarith
  have hg' : 0 < g := by linarith
  have he : 2*c/(1/(2*c*g)) = (2*c)^2*g := by field_simp
  refine (degree_bounds ha hab L).2.trans_eq ?_
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

theorem comparison_length {c g : ℝ} (hc : 1 ≤ c) (hg : 1 ≤ g) (hL : 1 ≤ L) :
    ((degree (1/(2*c*g)) (2*c) L + 1 : ℕ) : ℝ) ≤ 801*(L:ℝ)*c*Real.sqrt g := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₂ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h₁ hc) (Real.one_le_sqrt.mpr hg)
  push_cast
  linarith only [h₂,comparison_degree hc hg L]

end KE01.Refine
