module

public import FR11.Basic

/-!
# A finite signed sum-of-squares certificate for real phase retrieval

The integer identities below are tested on the entries of the matrices.
The soundness theorem works over the reals, without any algebraicity assumption
on the two signals.
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FR11.Certificate

variable {d n m r : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Tables (d n : ℕ) := Fin n → Fin d → Fin d → ℤ

def energy (x : Vec d) : ℝ := ∑ i, x i ^ 2

theorem energy_nonneg (x : Vec d) : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_pos {x : Vec d} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

def toFamily (A : Tables d n) : Family ℝ d n :=
  fun a => Matrix.of fun i j => (A a i j : ℝ)

def moment (A : Tables d n) (w : Fin n → ℤ) (i j k l : Fin d) : ℤ :=
  ∑ a, w a * A a i j * A a k l

/-- Both ways of matching the second argument of the forms must be included. -/
def Valid (A : Tables d n) (w : Fin n → ℤ) (c : ℤ) : Prop :=
  ∀ i j k l, moment A w i j k l + moment A w i l k j =
    if i = k then (if j = l then 2 * c else 0) else 0

def sqSum (A : Family ℝ d n) (w : Fin n → ℤ) (x y : Vec d) : ℝ :=
  ∑ a, (w a : ℝ) * (x ⬝ᵥ (A a *ᵥ y))^2

private theorem expand (A : Tables d n) (w : Fin n → ℤ) (x y : Vec d) :
    sqSum (toFamily A) w x y =
      ∑ i, ∑ k, ∑ j, ∑ l, ((moment A w i j k l : ℝ) * x i * x k * y j * y l) := by
  unfold sqSum moment
  simp only [toFamily, Matrix.mulVec, dotProduct, Matrix.of_apply, sq,
    Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro a _
  ring

theorem Valid.identity {A : Tables d n} {w : Fin n → ℤ} {c : ℤ} (h : Valid A w c)
    (x y : Vec d) :
    sqSum (toFamily A) w x y = (c : ℝ) * energy x * energy y := by
  have hh : sqSum (toFamily A) w x y + sqSum (toFamily A) w x y =
      ∑ i, ∑ k, ∑ j, ∑ l, (((moment A w i j k l + moment A w i l k j : ℤ) : ℝ) *
        x i * x k * y j * y l) := by
    rw [expand, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [Int.cast_add]
    ring
  unfold Valid at h
  have hp : ∀ i k : Fin d, (∑ j, ∑ l, (((moment A w i j k l +
      moment A w i l k j : ℤ) : ℝ) * x i * x k * y j * y l)) =
      if i = k then 2 * (c : ℝ) * (x i)^2 * energy y else 0 := by
    intro i k
    by_cases he : i = k
    · subst k
      simp only [h, ite_true, Int.cast_ite, Int.cast_zero, Int.cast_mul, Int.cast_ofNat,
        ite_mul, zero_mul, sum_ite_eq, mem_univ]
      unfold energy
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    · simp [h, he]
  simp only [hp, sum_ite_eq, mem_univ, ite_true, ← sum_mul, ← mul_sum] at hh
  unfold energy at *
  linarith

def prefixFamily (A : Tables d (m + r)) : Family ℝ d m :=
  fun a => toFamily A (Fin.castAdd r a)

theorem prefix_hermitian {A : Tables d (m+r)}
    (hs : ∀ a : Fin m, ∀ i j, A (Fin.castAdd r a) j i = A (Fin.castAdd r a) i j) :
    ∀ a, (prefixFamily A (m := m) (r := r) a).IsHermitian := by
  intro a
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial, prefixFamily, toFamily, of_apply, hs]

theorem Valid.bound {A : Tables d (m+r)} {w : Fin (m+r) → ℤ} {c b : ℤ}
    (h : Valid A w c) (hp : ∀ a : Fin m, w (Fin.castAdd r a) ≤ b)
    (hn : ∀ a : Fin r, w (Fin.natAdd m a) ≤ 0) (x y : Vec d) :
    (c : ℝ) * energy x * energy y ≤
      (b : ℝ) * energy (fun a : Fin m => x ⬝ᵥ (prefixFamily (r := r) A a *ᵥ y)) := by
  rw [← h.identity]
  unfold sqSum
  rw [Fin.sum_univ_add, energy, mul_sum]
  apply add_le_of_le_of_nonpos
  · exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (Int.cast_le.mpr (hp a)) (sq_nonneg _)
  · exact sum_nonpos fun a _ => mul_nonpos_of_nonpos_of_nonneg
      (Int.cast_nonpos.mpr (hn a)) (sq_nonneg _)

theorem nonsingular_of_bound {A : Family ℝ d m} {c b : ℝ} (hc : 0 < c)
    (h : ∀ x y, c * energy x * energy y ≤
      b * energy (fun a => x ⬝ᵥ (A a *ᵥ y))) : Nonsingular A := by
  intro x y hz
  by_contra! hxy
  have hp := mul_pos (mul_pos hc (energy_pos hxy.1)) (energy_pos hxy.2)
  have hu := h x y
  simp [energy, hz] at hu
  exact hp.not_ge hu

end FR11.Certificate

