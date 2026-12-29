module
public import FR09.Odd

/-!
# Doubling a skew Hadamard matrix in core coordinates

The classical doubling of skew Hadamard order q+1 gives order 2(q+1).
This implementation uses the imaginary Hermitian core, leaving one
border index in the new core of size 2q+1.
-/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

def HasSkew (q : ℕ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (W : Matrix G G ℂ),
    Fintype.card G = q ∧ SkewCore W

namespace SkewCore

variable {G : Type*} [Fintype G] [DecidableEq G] {W : Matrix G G ℂ}

def inner (W : Matrix G G ℂ) : Matrix (G ⊕ G) (G ⊕ G) ℂ :=
  fromBlocks W (W + Complex.I • (1 : Matrix G G ℂ)) (W - Complex.I • (1 : Matrix G G ℂ)) (-W)

def side : G ⊕ G → ℂ := Sum.elim (fun _ => -Complex.I) (fun _ => Complex.I)

def doubled (W : Matrix G G ℂ) : Matrix (Option (G ⊕ G)) (Option (G ⊕ G)) ℂ :=
  Matrix.of fun i j => match i, j with
    | none, none => 0
    | some x, none => side x
    | none, some y => -side y
    | some x, some y => inner W x y

private theorem inner_sq (h : SkewCore W) :
    inner W * inner W =
      let Y := (2 * Fintype.card G + 1 : ℂ) • (1 : Matrix G G ℂ) - (2 : ℂ) • allOne G
      fromBlocks Y 0 0 Y := by
  simp only [inner, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul,
    Complex.I_mul_I, h.square]
  exact ⟨by module, by module, by module, by module⟩

private theorem row_sum (h : SkewCore W) (i : G) : ∑ j, W i j = 0 := by
  simpa [Matrix.mul_apply,allOne] using congrArg (fun Y : Matrix G G ℂ => Y i i) h.rows

private theorem doubled_herm (h : SkewCore W) : (doubled W)ᴴ = doubled W := by
  have hi : (inner W)ᴴ = inner W := by
    simp [inner,fromBlocks_conjTranspose,h.herm,sub_eq_add_neg]
  ext i j
  rcases i with _|i <;> rcases j with _|j
  · simp [doubled]
  · cases j <;> simp [doubled, side]
  · cases i <;> simp [doubled, side]
  · exact congrArg (fun Y : Matrix (G ⊕ G) (G ⊕ G) ℂ => Y i j) hi

private theorem doubled_signs (h : SkewCore W) (i j : Option (G ⊕ G)) (hne : i ≠ j) :
    doubled W i j = Complex.I ∨ doubled W i j = -Complex.I := by
  rcases i with _|i <;> rcases j with _|j
  · exact False.elim (hne rfl)
  · cases j <;> simp [doubled, side]
  · cases i <;> simp [doubled, side]
  · rcases i with i|i <;> rcases j with j|j
    · exact h.signs i j (by simpa using hne)
    · by_cases he : i = j
      · subst j
        simp [doubled,inner,h.diag]
      · simpa [doubled,inner,he] using h.signs i j he
    · by_cases he : i = j
      · subst j
        simp [doubled,inner,h.diag]
      · simpa [doubled,inner,he] using h.signs i j he
    · rcases h.signs i j (by simpa using hne) with hi|hi <;> simp [doubled,inner,hi]

private theorem doubled_rows (h : SkewCore W) : doubled W * allOne _ = 0 := by
  ext i j
  rcases i with _|i
  · simp [Matrix.mul_apply,allOne,Fintype.sum_option,Fintype.sum_sum_type,doubled,side]
  · cases i <;>
      simp [Matrix.mul_apply,allOne,Fintype.sum_option,Fintype.sum_sum_type,doubled,side,
        inner,Finset.sum_add_distrib,Finset.sum_sub_distrib, h.row_sum, Matrix.one_apply]

private theorem lower (h : SkewCore W) (i : G ⊕ G) :
    (doubled W * doubled W) (some i) none = -1 := by
  cases i <;>
    simp [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_sum_type,doubled,side,
      inner,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      h.row_sum, Matrix.one_apply]

private theorem doubled_square (h : SkewCore W) :
    doubled W * doubled W =
      (Fintype.card (Option (G ⊕ G)) : ℂ) • (1 : Matrix _ _ ℂ) - allOne _ := by
  ext i j
  rcases i with _|i <;> rcases j with _|j
  · simp [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_sum_type,doubled,side, allOne]
  · have hh : (doubled W * doubled W)ᴴ = doubled W * doubled W := by
      rw [conjTranspose_mul, h.doubled_herm]
    rw [← hh, conjTranspose_apply, h.lower]
    simp [allOne]
  · rw [h.lower]
    simp [allOne]
  · rw [Matrix.mul_apply,Fintype.sum_option]
    change side i * (-side j) + (inner W * inner W) i j = _
    rw [h.inner_sq]
    cases i <;> cases j <;> simp [side, allOne, Matrix.one_apply, two_mul] <;> ring

theorem double (h : SkewCore W) : SkewCore (doubled W) where
  herm := h.doubled_herm
  diag := by
    rintro (_|i)
    · rfl
    · cases i <;> simp [doubled, inner, h.diag]
  signs := h.doubled_signs
  rows := h.doubled_rows
  square := h.doubled_square

end SkewCore

theorem HasSkew.double {q : ℕ} (h : HasSkew q) : HasSkew (2*q+1) := by
  obtain ⟨G,f,t,W,hc,hW⟩ := h
  exact ⟨Option (G ⊕ G),inferInstance,inferInstance,SkewCore.doubled W,
    by simp [hc,two_mul],hW.double⟩

theorem HasSkew.odd_etf {q : ℕ} (h : HasSkew q) (hq : 3 ≤ q) : ExistsETF q := by
  obtain ⟨G,f,t,W,rfl,hW⟩ := h
  exact hW.odd_etf hq

theorem skew_pp {q : ℕ} (hq : IsPrimePow q) (h : q % 4 = 3) : HasSkew q := by
  classical
  obtain ⟨F,f,t,hc⟩ := field_of_pp hq
  obtain ⟨W,hW⟩ := paley_skew F (by rw [hc,h])
  exact ⟨F,t,inferInstance,W,hc,hW⟩

theorem HasSkew.product {m q : ℕ} (h : HasSkew q) (hm : 2 ≤ m)
    (hp : IsPrimePow (2*m-1)) (hb : 2*m < q) : ExistsETF (m*q) := by
  obtain ⟨G,f,t,W,rfl,hW⟩ := h
  obtain ⟨ι,_,_,X,M,hn,hX,hM⟩ := paley_seed hm hp
  exact multiply hn hX hM hW (by omega) (by omega)

end FR09
