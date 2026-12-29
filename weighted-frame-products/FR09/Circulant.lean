module
public import FR09.Data

/-! Two-block construction, doubling and complementary sequences. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

def block (A B : Matrix ι ι ℂ) := fromBlocks A B Bᴴ (-A)

/-- Normality of B and the two commutations suffice. -/
theorem block_sq_iff (hc : A * B = B * A) (hd : Bᴴ * A = A * Bᴴ)
    (hn : Bᴴ * B = B * Bᴴ) (z : ℂ) :
    block A B * block A B = z • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) ↔
      A * A + B * Bᴴ = z • (1 : Matrix ι ι ℂ) := by
  unfold block
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hc, hd, hn, add_neg_cancel, smul_zero]
  rw [add_comm (B * Bᴴ)]
  simp

theorem block_iff (ha : Aᴴ = A) (hz : ∀ i, A i i = 0)
    (ha' : ∀ i j, i ≠ j → ‖A i j‖ = 1) (hb : ∀ i j, ‖B i j‖ = 1)
    (hc : A * B = B * A) (hd : Bᴴ * A = A * Bᴴ) (hn : Bᴴ * B = B * Bᴴ) :
    Conference (block A B) ↔ A * A + B * Bᴴ =
      (2 * (Fintype.card ι : ℂ) - 1) • (1 : Matrix ι ι ℂ) := by
  have e : (Fintype.card (ι ⊕ ι) : ℂ) = 2 * Fintype.card ι := by simp [two_mul]
  constructor
  · intro h
    have hh := h.square
    rw [block_sq_iff hc hd hn, e] at hh
    exact hh
  intro hs
  refine ⟨?_,?_,?_,by rw [block_sq_iff hc hd hn, e, hs]⟩
  · simp [block, fromBlocks_conjTranspose, ha]
  · rintro (i|i) <;> simp [block,hz]
  · rintro (i|i) (j|j) hij <;> simp at hij <;> simp [block, *]

theorem double_conference (h : Conference A) :
    Conference (block A (A + Complex.I • (1 : Matrix ι ι ℂ))) := by
  have he : (A + Complex.I • (1 : Matrix ι ι ℂ))ᴴ =
      A + (-Complex.I) • (1 : Matrix ι ι ℂ) := by simp [h.herm]
  apply (block_iff h.herm h.diag h.flat _ _ _ _).mpr
  · rw [he]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, h.square, smul_add, smul_smul, neg_mul, Complex.I_mul_I]
    module
  · intro i j
    by_cases hij : i = j
    · subst j; simp [h.diag]
    · simp [hij,h.flat i j hij]
  · simp [Matrix.mul_add, Matrix.add_mul]
  · rw [he]
    simp [Matrix.mul_add, Matrix.add_mul]
  · rw [he]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module

theorem ExistsETF.double {d : ℕ} (hd : 1 ≤ d) (h : ExistsETF d) : ExistsETF (2*d) := by
  obtain ⟨X,hX⟩ := (existsETF_iff hd).mp h
  exact (double_conference hX).existsETF (by omega) (by simp [two_mul])

theorem ExistsETF.pow_two_mul {d : ℕ} (hd : 1 ≤ d) (h : ExistsETF d) (k : ℕ) :
    ExistsETF (2^k*d) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact ih.double (Nat.mul_pos (by positivity) hd)

section Sequences
variable [AddCommGroup ι] {a b : ι → ℂ}

/-- Sum over shifts in a finite abelian group. The cyclic case uses ZMod d. -/
def corr (a b : ι → ℂ) (s : ι) :=
  ∑ j, (a j * star (a (j + s)) + b j * star (b (j + s)))

structure Admissible (a b : ι → ℂ) : Prop where
  zero : a 0 = 0
  reflection : ∀ j, a (-j) = star (a j)
  unitA : ∀ j, j ≠ 0 → ‖a j‖ = 1
  unitB : ∀ j, ‖b j‖ = 1

omit [DecidableEq ι] in
theorem corr_entry (a b : ι → ℂ) (i j : ι) :
    (circulant a * (circulant a)ᴴ + circulant b * (circulant b)ᴴ) i j =
      corr a b (j-i) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, circulant_apply, corr,
    ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply, show i - x + (j - i) = j - x by abel]

theorem complementary_iff (h : Admissible a b) :
    Conference (block (circulant a) (circulant b)) ↔
      ∀ s, corr a b s = if s = 0 then (2 * Fintype.card ι - 1 : ℂ) else 0 := by
  have hh : (circulant a)ᴴ = circulant a := by
    ext i j
    rw [conjTranspose_apply, circulant_apply, circulant_apply, ← h.reflection, neg_sub]
  rw [block_iff (B := circulant b) hh (by simp [h.zero])
    (fun i j hij => h.unitA _ (sub_ne_zero.mpr hij)) (fun i j => h.unitB _)
    (circulant_mul_comm _ _) (by rw [conjTranspose_circulant, circulant_mul_comm])
    (by rw [conjTranspose_circulant, circulant_mul_comm])]
  constructor
  · intro he s
    have he' := corr_entry a b 0 s
    rw [hh, he, sub_zero] at he'
    simpa [Matrix.one_apply, eq_comm] using he'.symm
  · intro hc
    ext i j
    have he := corr_entry a b i j
    rw [hh, hc] at he
    rw [he]
    simp [Matrix.one_apply, sub_eq_zero, eq_comm]

theorem complementary_frame (h : Admissible a b)
    (hc : ∀ s, corr a b s = if s = 0 then (2 * Fintype.card ι - 1 : ℂ) else 0) :
    ExistsETF (Fintype.card ι) :=
  ((complementary_iff h).mpr hc).existsETF Fintype.card_pos (by simp [two_mul])

end Sequences
end FR09
