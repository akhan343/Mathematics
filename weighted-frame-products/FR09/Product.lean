module
public import FR09.Phases

/-! A weighted product for a conference matrix with a reversing monomial symmetry. -/
@[expose] public section
noncomputable section
open Matrix
open scoped Kronecker
namespace FR09

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X M : Matrix ι ι ℂ} {A B : Matrix κ κ ℂ}

/-- A third Hermitian matrix from two anticommuting Hermitian matrices. -/
def third (X M : Matrix ι ι ℂ) := Complex.I • (X * M)

theorem Reverses.third_herm (r : Reverses X M) (h : Conference X) :
    (third X M)ᴴ = third X M := by
  simp [third, h.herm, r.herm, r.anti]

theorem Reverses.third_x (r : Reverses X M) :
    third X M * X = -(X * third X M) := by
  rw [third, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, r.anti,
    Matrix.mul_neg, smul_neg]

theorem Reverses.third_m (r : Reverses X M) :
    M * third X M = -(third X M * M) := by
  rw [third, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc M X M, r.anti,
    Matrix.neg_mul, smul_neg]

theorem Reverses.third_sq (r : Reverses X M) (h : Conference X) :
    third X M * third X M = ((Fintype.card ι : ℂ) - 1) • (1 : Matrix ι ι ℂ) := by
  rw [third, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    Matrix.mul_assoc, ← Matrix.mul_assoc M X M, r.anti, Matrix.neg_mul, Matrix.mul_assoc X M M,
    r.sq, Matrix.mul_one, Matrix.mul_neg, neg_one_smul, neg_neg, h.square]

theorem Reverses.disjoint (r : Reverses X M) (h : Conference X) (i j : ι) :
    (third X M i j = 0 ∧ ‖M i j‖ = 1) ∨ (‖third X M i j‖ = 1 ∧ M i j = 0) := by
  obtain ⟨k,hk,hk'⟩ := r.mono j
  have he : third X M i j = Complex.I * (X i k * M k j) := by
    rw [third, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · intro b _ hb
      rw [hk' b hb, mul_zero]
    · simp
  by_cases hik : i = k
  · subst i
    exact Or.inl ⟨by rw [he, h.diag, zero_mul, mul_zero],hk⟩
  · exact Or.inr ⟨by simp [he, h.flat _ _ hik, hk], hk' _ hik⟩

def product (X M : Matrix ι ι ℂ) (A B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  X ⊗ₖ (1 : Matrix κ κ ℂ) + third X M ⊗ₖ A + M ⊗ₖ B

omit [DecidableEq ι] [DecidableEq κ] in
private theorem cancel_tensors {S T : Matrix ι ι ℂ} {U V : Matrix κ κ ℂ}
    (ha : T * S = -(S * T)) (hc : U * V = V * U) :
    (T ⊗ₖ V) * (S ⊗ₖ U) = -((S ⊗ₖ U) * (T ⊗ₖ V)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha, hc]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp

theorem product_square (h : Conference X) (r : Reverses X M)
    (p : PhasePair A B (Fintype.card ι)) :
    product X M A B * product X M A B =
      ((Fintype.card (ι × κ) : ℂ) - 1) • (1 : Matrix (ι × κ) (ι × κ) ℂ) := by
  have ha := cancel_tensors r.third_x (show (1 : Matrix κ κ ℂ) * A = A * 1 by simp)
  have hb := cancel_tensors r.anti (show (1 : Matrix κ κ ℂ) * B = B * 1 by simp)
  have hc := cancel_tensors r.third_m p.comm
  unfold product
  simp only [Matrix.add_mul, Matrix.mul_add, ha, hb, hc]
  conv_lhs =>
    abel_nf
  simp only [← mul_kronecker_mul, Matrix.one_mul, h.square, r.third_sq h, r.sq,
    smul_kronecker, one_kronecker_one]
  have he := congrArg (fun D : Matrix κ κ ℂ => (1 : Matrix ι ι ℂ) ⊗ₖ D) p.balance
  simp only [kronecker_add, kronecker_smul, one_kronecker_one] at he
  rw [Fintype.card_prod, Nat.cast_mul]
  linear_combination (norm := module) he

theorem product_conference (h : Conference X) (r : Reverses X M)
    (p : PhasePair A B (Fintype.card ι)) : Conference (product X M A B) where
  herm := by
    simp only [product, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one,
      r.third_herm h, h.herm, r.herm, p.hermA, p.hermB]
  diag := by
    rintro ⟨i,k⟩
    simp [product, h.diag, p.diagA, p.diagB]
  flat := by
    rintro ⟨i,k⟩ ⟨j,l⟩ hne
    by_cases he : k = l
    · subst l
      have hij : i ≠ j := by intro h'; exact hne (by rw [h'])
      simp [product, p.diagA, p.diagB, h.flat _ _ hij]
    · rcases r.disjoint h i j with ⟨ht,hm⟩ | ⟨ht,hm⟩
      · simp [product, he, ht, hm, p.flatB k l he]
      · simp [product, he, ht, hm, p.flatA k l he]
  square := product_square h r p

theorem multiply {m : ℕ} (hm : Fintype.card ι = 2*m)
    (h : Conference X) (r : Reverses X M) {W : Matrix κ κ ℂ} (hw : SkewCore W)
    (hn : 2 < Fintype.card ι) (hq : Fintype.card ι < Fintype.card κ) :
    ExistsETF (m * Fintype.card κ) := by
  obtain ⟨A,B,p⟩ := hw.phasePair hn hq
  apply (product_conference h r p).existsETF
  · exact Nat.mul_pos (by omega) (by omega)
  · rw [Fintype.card_prod, hm, Nat.mul_assoc]

end FR09
