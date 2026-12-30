import KE01.IdealInverse

/-! # Entrywise-stable packed Newton–Schulz inversion

Each rounded multiplication prepares the left operand once and processes
all columns of the right operand with the same packed vector. Only the exact
reference iteration uses spectral information in its proof. The computed
iteration makes a fixed number of calls, including on inputs outside the
positive definite promise. The charge bounds include comparisons. -/

noncomputable section
open Matrix Finset
namespace KE01.Quadratic
open Radix (bound bound_one bound_pos bound_add Entry sq_entry)
variable {r p i a : ℕ} {K X Y A B : Mat r} {δ ε : ℝ}

/-- A rounded dense product with one shared setup. -/
def product (p : ℕ) (A B : Mat r) : Work (Mat r) :=
  let w := Radix.prepare p A
  let u := fun j => Radix.act p r w.val (B.col j)
  ⟨Matrix.of (fun i j => (u j).val i), w.ops + ∑ j, (u j).ops⟩

theorem product_cost (hp : 10 ≤ p) (A B : Mat r) :
    (product p A B).ops ≤ 500000*p^2*(1+r^2) := by
  have h : 1 ≤ p := by omega
  have hv : ∑ j, (Radix.act p r (Radix.prepare p A).val (B.col j)).ops ≤
      r*(100000*p^2*(1+r+r)) := by
    refine (Finset.sum_le_sum (s:=univ) (fun j _ => Radix.act_cost h r
      (Radix.prepare p A).val (B.col j))).trans_eq ?_
    simp
  refine (Nat.add_le_add (Radix.prepare_cost h A) hv).trans ?_
  have hu : r ≤ r^2 := Nat.le_self_pow (by decide) _
  linarith [Nat.mul_le_mul_left (p^2) hu, Nat.zero_le (p^2), Nat.zero_le (p^2*r^2)]

/-- Explicit maximum entrywise discrepancy. -/
def Near (A B : Mat r) (δ : ℝ) := ∀ i j, |A i j - B i j| ≤ δ

theorem product_error (hp : 10 ≤ p) (hr : r ≤ 2^p)
    (hA : Entry A (120*p^2)) (hB : Entry B (120*p^2)) :
    Near (product p A B).val (A * B) (bound (9000*p^2))⁻¹ := by
  intro i j
  have hr' : r ≤ 2^(2*p) := hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := ((Radix.act_spec (L:=p) (by omega) hr' hr' hA).2 (B.col j)).2
    (fun k => hB k j)
  have ht := sq_le_sq.mp ((sq_entry _ i).trans hs)
  rw [abs_of_pos (by positivity : 0 < ((2:ℝ)^(9000*p^2))⁻¹)] at ht
  exact ht

/-- Compute the dyadic starting rate by halving. In a step the two
entrywise updates use one addition and one subtraction per position. -/
def iterate (K : Mat r) (p : ℕ) : ℕ → Work (Mat r)
  | 0 =>
    let s := Radix.halving (4*p)
    ⟨s.val • 1,s.ops+r^2⟩
  | i+1 =>
    let x := iterate K p i
    let y := product p K x.val
    let z := product p x.val y.val
    ⟨x.val+x.val-z.val, x.ops+y.ops+z.ops+2*r^2⟩

def invert (K : Mat r) (p : ℕ) := iterate K p (8*p)

theorem iterate_cost (hp : 10 ≤ p) (K : Mat r) (i : ℕ) :
    (iterate K p i).ops ≤ 4*p+r^2+i*(1000000*p^2*(1+r^2)+2*r^2) := by
  induction i with
  | zero => simp [iterate, (Radix.halving_spec _).2]
  | succ i ih =>
    dsimp only [iterate]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ih (product_cost hp _ _))
      (product_cost hp _ _)) _).trans_eq ?_
    ring

theorem invert_cost (hp : 10 ≤ p) (K : Mat r) :
    (invert K p).ops ≤ 10^10*p^3*(1+r^2) := by
  refine (iterate_cost hp K _).trans ?_
  have hu : p ≤ p^3 := Nat.le_self_pow (by decide) _
  have hv := Nat.mul_le_mul_right (r^2) (show 1 ≤ p from by omega)
  linarith [Nat.mul_le_mul_right (r^2) hu, Nat.zero_le (p^3), Nat.zero_le (p^3*r^2)]


theorem Near.weaken (h : Near A B δ) (hδε : δ ≤ ε) : Near A B ε :=
  fun i j => (h i j).trans hδε

theorem Near.chain (h : Near A B δ) (g : Near B X ε) : Near A X (δ+ε) :=
  fun i j => (abs_sub_le _ _ _).trans (add_le_add (h i j) (g i j))

private theorem increase {a b : ℕ} (h : a ≤ b) : bound a ≤ bound b :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

private theorem next_bound (a : ℕ) : bound (a+1) = 2 * bound a := pow_succ' _ _

/-- One entry of an approximate matrix is close enough that a single
additional bit covers its integer range. -/
theorem Near.expand (h : Near A B δ) (hδ : δ ≤ 1) (hB : Entry B a) : Entry A (a+1) := by
  intro i j
  rw [next_bound]
  have hu := (abs_sub_le (A i j) (B i j) 0)
  simp only [sub_zero] at hu
  linarith [h i j, hB i j, bound_one a]

theorem Near.multiply (hr : r ≤ 2^p) (hδ : 0 ≤ δ)
    (h : Near A X δ) (g : Near B Y δ) (hX : Entry X a) (hB : Entry B a) :
    Near (A*B) (X*Y) (δ * bound (p+a+1)) := by
  intro i j
  have hr' : (r:ℝ) ≤ bound p := by unfold bound; exact_mod_cast hr
  rw [Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  have hh (l : Fin r) :
      |A i l * B l j - X i l * Y l j| ≤ δ * bound a + bound a * δ := by
    rw [show A i l * B l j - X i l * Y l j =
      (A i l - X i l) * B l j + X i l * (B l j - Y l j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (h i l) (hB l j) (abs_nonneg _) hδ)
      (mul_le_mul (hX i l) (g l j) (abs_nonneg _) (bound_pos a).le)
  refine (Radix.sum_abs hh).trans ?_
  have ha := bound_pos a
  refine (mul_le_mul_of_nonneg_right hr' (by positivity)).trans_eq ?_
  rw [next_bound, bound_add]
  ring

/-- Round only inside the two product calls. Propagate both input errors
and the additional error of the packed multiplication. -/
theorem product_near (hp : 10 ≤ p) (hr : r ≤ 2^p)
    (hδ : (bound (9000*p^2))⁻¹ ≤ δ) (ha : a ≤ 120*p^2)
    (h : Near A X δ) (g : Near B Y δ) (hA : Entry A a) (hX : Entry X a)
    (hB : Entry B a) : Near (product p A B).val (X*Y) (δ * bound (p+a+2)) := by
  have hd : 0 ≤ δ := (inv_pos.mpr (bound_pos _)).le.trans hδ
  have hs := product_error hp hr (hA.mono ha) (hB.mono ha)
  refine ((hs.weaken hδ).chain (h.multiply hr hd g hX hB)).weaken ?_
  rw [show p+a+2=p+a+1+1 by omega,next_bound (p+a+1)]
  linarith [le_mul_of_one_le_right hd (bound_one (p+a+1))]


/-- A defect budget growing by a factor of 2^(20p) per step. -/
def tolerance (p i : ℕ) := bound (20*p*i) / bound (1000*p^2)

theorem tolerance_low (p i : ℕ) :
    (bound (9000*p^2))⁻¹ ≤ tolerance p i := by
  rw [tolerance, ← one_div]
  exact div_le_div₀ (bound_pos _).le (bound_one _) (bound_pos _)
    (increase (by omega))

theorem tolerance_high (hi : i ≤ 8*p) :
    tolerance p i ≤ (bound (2*p))⁻¹ := by
  rw [tolerance, ← one_div, div_le_div_iff₀ (bound_pos _) (bound_pos _), one_mul,
    ← bound_add]
  apply increase
  have hi' := Nat.mul_le_mul_left (20*p) hi
  have hp : p ≤ p^2 := Nat.le_self_pow (by decide) _
  linarith [Nat.zero_le (p^2)]

theorem tolerance_succ (p i : ℕ) :
    tolerance p (i+1) = tolerance p i * bound (20*p) := by
  unfold tolerance
  rw [Nat.mul_succ, bound_add]
  ring

private theorem twice_close {U V : Mat r}
    (h : Near A B δ) (g : Near U V ε) :
    Near (A+A-U) (B+B-V) (δ+δ+ε) := by
  intro i j
  have ha := abs_le.mp (h i j)
  have hb := abs_le.mp (g i j)
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.add_apply,abs_le]
  constructor <;> linarith


theorem rounded_step (hp : 10 ≤ p) (hr : r ≤ 2^p) (hi : i+1 ≤ 8*p)
    (hK : Entry K p) (hY : Entry Y (2*p)) (h : Near X Y (tolerance p i)) :
    Near (X+X-(product p X (product p K X).val).val)
      (Y+Y-Y*(K*Y)) (tolerance p (i+1)) := by
  have hp' : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have hlo := tolerance_low p i
  have hn : 0 ≤ tolerance p i := (inv_pos.mpr (bound_pos _)).le.trans hlo
  have hh : (bound (2*p))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (bound_one _)
  have hsmall : tolerance p (i+1) ≤ 1 := (tolerance_high hi).trans hh
  have hx : Entry X (3*p) :=
    (h.expand ((tolerance_high (by omega : i ≤ 8*p)).trans hh) hY).mono (by omega)
  have hk : Near K K (tolerance p i) := by
    intro j l
    simpa using hn
  have h₁ : Near (product p K X).val (K*Y) (tolerance p i * bound (6*p)) := by
    refine (product_near hp hr hlo (a:=3*p) (by omega) hk h
      (hK.mono (by omega)) (hK.mono (by omega)) hx).weaken ?_
    exact mul_le_mul_of_nonneg_left (increase (by omega)) hn
  have h₂ : Entry (product p K X).val (5*p) := by
    have hu : tolerance p i * bound (6*p) ≤ tolerance p (i+1) := by
      rw [tolerance_succ]
      exact mul_le_mul_of_nonneg_left (increase (by omega)) hn
    exact (h₁.expand (hu.trans hsmall) (hK.mul hY hr)).mono (by omega)
  have he : tolerance p i ≤ tolerance p i * bound (6*p) :=
    le_mul_of_one_le_right hn (bound_one _)
  have h₃ : Near (product p X (product p K X).val).val (Y*(K*Y))
      (tolerance p i * bound (14*p)) := by
    refine (product_near hp hr (hlo.trans he) (a:=5*p) (by omega) (h.weaken he) h₁
      (hx.mono (by omega)) (hY.mono (by omega)) h₂).weaken ?_
    rw [mul_assoc,← bound_add]
    exact mul_le_mul_of_nonneg_left (increase (by omega)) hn
  refine (twice_close h h₃).weaken ?_
  rw [tolerance_succ]
  have h₄ := mul_le_mul_of_nonneg_left (increase (by omega : 14*p+1+1 ≤ 20*p)) hn
  rw [next_bound (14*p+1),next_bound (14*p)] at h₄
  linarith [le_mul_of_one_le_right hn (bound_one (14*p))]


theorem iterate_near (hp : 10 ≤ p) (hr : r ≤ 2^p) (hK : Entry K p)
    (hY : ∀ j, Entry (ideal K p j) (2*p)) (hi : i ≤ 8*p) :
    Near (iterate K p i).val (ideal K p i) (tolerance p i) := by
  induction i with
  | zero =>
    have hn : 0 ≤ tolerance p 0 := (inv_pos.mpr (bound_pos _)).le.trans (tolerance_low _ _)
    intro a b
    simp [iterate,ideal,rate,(Radix.halving_spec _).1,hn]
  | succ j ih =>
    rw [iterate,ideal]
    exact rounded_step hp hr hi hK (hY j) (ih (by omega))

theorem invert_from_ideal (hp : 10 ≤ p) (hr : r ≤ 2^p) (hK : Entry K p)
    (hY : ∀ j, Entry (ideal K p j) (2*p))
    (hD : ∀ a b, |ideal K p (8*p) a b - K⁻¹ a b| ≤ (bound (2*p))⁻¹) :
    (invert K p).ops ≤ 10^10*p^3*(1+r^2) ∧
      ∀ a b, |(invert K p).val a b - K⁻¹ a b| ≤ (bound p)⁻¹ := by
  refine ⟨invert_cost hp K, ?_⟩
  have hs := (iterate_near hp hr hK hY (le_refl (8*p))).weaken (tolerance_high le_rfl)
  refine (Near.chain hs (show Near (ideal K p (8*p)) K⁻¹ (bound (2*p))⁻¹ from hD)).weaken ?_
  rw [← two_mul, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (bound_pos _) (bound_pos _),
    one_mul, ← next_bound]
  exact increase (by omega)


/-- A packed approximate inverse of a bounded positive definite matrix.
The cost accounts for all 8p iterations, both rounded products per step,
and the initialization. No matrix multiplication premise is needed. -/
theorem invert_spec (hp : 10 ≤ p) (hr : r ≤ 2^p) (hK : K.PosDef) (hb : Entry K p)
    (hl : ∀ x, (bound p)⁻¹ * len2 x ≤ x ⬝ᵥ (K *ᵥ x)) :
    (invert K p).ops ≤ 10^10*p^3*(1+r^2) ∧
      ∀ a b, |(invert K p).val a b - K⁻¹ a b| ≤ (bound p)⁻¹ := by
  obtain ⟨hY,hD⟩ := ideal_spec hp hr hK hb hl
  exact invert_from_ideal hp hr hb hY hD

#print axioms invert_spec

end KE01.Quadratic
