import KE01.Kernel

/-! A cubic, division-safe reference implementation of the core inverse.
Insert the columns of a positive definite matrix one by one into the identity.
All mixed matrices are invertible even though they need not be symmetric. -/
noncomputable section
open Matrix Finset
namespace KE01.Cubic
variable {n : ℕ}

def part (M : Mat n) (t : ℕ) : Mat n :=
  Matrix.of fun i j => if j.val < t then M i j else (1 : Mat n) i j

def deltaCol (M : Mat n) (j : Fin n) : Vec n := M.col j - Pi.single j 1

theorem part_val (M : Mat n) (t : ℕ) (x : Vec n) :
    let y := fun i : Fin n => if i.val < t then x i else 0
    part M t *ᵥ x = M *ᵥ y + (x - y) := by
  intro y
  have hd : x - y = (1 : Mat n) *ᵥ (x - y) := (one_mulVec _).symm
  conv_rhs => rhs; rw [hd]
  funext i
  simp only [Pi.add_apply, mulVec, dotProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val < t <;> simp [part, y, h]

theorem part_unit {M : Mat n} (hp : M.PosDef) (t : ℕ) : IsUnit (part M t) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x z h
  let w := x - z
  let y := fun i : Fin n => if i.val < t then w i else 0
  have he : M *ᵥ y + (w - y) = 0 := by
    rw [← part_val M t w]
    exact (mulVec_sub _ _ _).trans (sub_eq_zero.mpr h)
  have ho : y ⬝ᵥ (w-y) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < t <;> simp [y, hi]
  have hz : y = 0 := by
    by_contra hn
    have hv := congrArg (dotProduct y) he
    rw [dotProduct_add, ho, add_zero, dotProduct_zero] at hv
    exact (show 0 < y ⬝ᵥ (M *ᵥ y) by simpa using hp.dotProduct_mulVec_pos hn).ne' hv
  rw [hz, mulVec_zero, zero_add, sub_zero] at he
  exact sub_eq_zero.mp he

theorem part_step (M : Mat n) (j : Fin n) (x : Vec n) :
    part M (j.val+1) *ᵥ x = part M j *ᵥ x + x j • deltaCol M j := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply]
  have hm : (part M (j.val+1) *ᵥ x) i - (part M j *ᵥ x) i =
      x j * deltaCol M j i := by
    simp only [mulVec, dotProduct, ← sum_sub_distrib]
    rw [sum_eq_single j]
    · simp [part, deltaCol, Matrix.col, Matrix.one_apply, Pi.single_apply]
      split <;> ring
    · intro a _ ha
      have he : a.val < j.val + 1 ↔ a.val < j.val := by omega
      simp only [part, Matrix.of_apply, he, sub_self]
    · simp
  exact (sub_eq_iff_eq_add'.mp hm)

def insertCol (X : Mat n) (u : Vec n) (j : Fin n) : Mat n :=
  let z := X *ᵥ u
  X - vecMulVec z ((1 + z j)⁻¹ • X j)

theorem update {B C : Mat n} {u : Vec n} {j : Fin n} (hB : IsUnit B) (hC : IsUnit C)
    (hc : ∀ x, C *ᵥ x = B *ᵥ x + x j • u) :
    1 + (B⁻¹ *ᵥ u) j ≠ 0 ∧ insertCol B⁻¹ u j = C⁻¹ := by
  let z := B⁻¹ *ᵥ u
  have hi (v : Vec n) : B *ᵥ (B⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv B ((isUnit_iff_isUnit_det _).mp hB), one_mulVec]
  have hz : C *ᵥ z = (1 + z j) • u := by rw [hc, add_smul, one_smul, show B *ᵥ z = u from hi u]
  have hn : 1 + z j ≠ 0 := by
    intro hh
    rw [hh, zero_smul] at hz
    have h0 := mulVec_injective_of_isUnit hC (hz.trans (mulVec_zero _).symm)
    rw [h0, Pi.zero_apply, add_zero] at hh
    exact one_ne_zero hh
  refine ⟨hn, (inv_eq_right_inv ?_).symm⟩
  apply ext_of_mulVec_single
  intro a
  rw [← mulVec_mulVec, one_mulVec]
  generalize (Pi.single a 1 : Vec n) = v
  have hv : insertCol B⁻¹ u j *ᵥ v =
      B⁻¹ *ᵥ v - ((1+z j)⁻¹ * (B⁻¹ *ᵥ v) j) • z := by
    unfold insertCol
    rw [sub_mulVec, vecMulVec_mulVec, smul_dotProduct]
    funext i
    simp [z, mulVec, mul_comm]
  rw [hv, mulVec_sub, mulVec_smul, hz, hc, hi, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hn, one_mul, add_sub_cancel_right]


/-- Each step subtracts n coordinates, multiplies a dense matrix by a vector,
adds and inverts a scalar, scales n coordinates, forms an outer product and
subtracts the result. -/
def stepCost (n : ℕ) := n + 2*n^2 + 2 + n + n^2 + n^2

def invertAux (M : Mat n) : ℕ → Work (Mat n)
  | 0 => ⟨1,0⟩
  | t+1 =>
    let b := invertAux M t
    if h : t < n then
      let j : Fin n := ⟨t,h⟩
      ⟨insertCol b.val (deltaCol M j) j, b.ops + stepCost n⟩
    else b

theorem aux_spec {M : Mat n} (hp : M.PosDef) (t : ℕ) (ht : t ≤ n) :
    (invertAux M t).val = (part M t)⁻¹ ∧ (invertAux M t).ops = t * stepCost n := by
  induction t with
  | zero =>
    have hz : part M 0 = 1 := by ext; simp [part]
    simp [invertAux, hz]
  | succ t ih =>
    have hj : t < n := ht
    let j : Fin n := ⟨t,hj⟩
    have h := update (part_unit hp t) (part_unit hp (t+1)) (part_step M j)
    obtain ⟨hv, hw⟩ := ih (by omega)
    rw [invertAux, dite_eq_left hj]
    simp only [hv, hw, Nat.succ_mul, and_true]
    exact h.2

theorem pivot {M : Mat n} (hp : M.PosDef) (j : Fin n) :
    1 + ((invertAux M j.val).val *ᵥ deltaCol M j) j ≠ 0 := by
  rw [(aux_spec hp j.val j.isLt.le).1]
  exact (update (part_unit hp j.val) (part_unit hp (j.val+1)) (part_step M j)).1

theorem invert_spec {M : Mat n} (hp : M.PosDef) :
    (invertAux M n).val = M⁻¹ ∧ (invertAux M n).ops = n * stepCost n := by
  have hz : part M n = M := by ext i j; simp [part]
  simpa only [hz] using aux_spec hp n le_rfl

def invert (C : Mat n) : Work (Mat n) :=
  let b := invertAux (Cᵀ * C) n
  ⟨b.val * Cᵀ, 2*n^3 + b.ops + 2*n^3⟩

def inverseCost (n : ℕ) := 2*n^3 + n * stepCost n + 2*n^3

theorem invert_correct {C : Mat n} (h : IsUnit C) :
    (invert C).val = C⁻¹ ∧ (invert C).ops = inverseCost n := by
  have hg : (Cᵀ * C).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self C (mulVec_injective_of_isUnit h)
  obtain ⟨he,hc⟩ := invert_spec hg
  simp only [invert, he, hc, inverseCost, and_true]
  have he' : ((Cᵀ * C)⁻¹ * Cᵀ) * C = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg.isUnit)]
  exact (inv_eq_left_inv he').symm

end KE01.Cubic
