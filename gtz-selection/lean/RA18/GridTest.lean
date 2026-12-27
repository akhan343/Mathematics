module
public import RA18.Grid
@[expose] public section

/-! A finite integer decision procedure for the rounded obstruction, including
a version with a prescribed bound on the number of distinct rows. -/
open Matrix Finset
namespace RA18.Grid
variable {n r : ℕ}

abbrev Entry (n : ℕ) := Fin (2 * n ^ 4 + 1)

/-- The coordinate box is encoded by integers shifted by n^4. -/
def decode (a : Entry n) : ℤ := (a.val : ℤ) - (n:ℤ)^4

lemma decode_bound (a : Entry n) : |decode a| ≤ (n:ℤ)^4 := by
  have h : (a.val:ℤ) < 2*(n:ℤ)^4 + 1 := by exact_mod_cast a.isLt
  rw [abs_le, decode]
  omega

lemma encode (x : ℤ) (h : |x| ≤ (n:ℤ)^4) : ∃ a : Entry n, decode a = x := by
  rw [abs_le] at h
  let y := (x + (n:ℤ)^4).toNat
  have hy : (y:ℤ) = x + (n:ℤ)^4 := Int.toNat_of_nonneg (by omega)
  have h' : (y:ℤ) < 2*(n:ℤ)^4 + 1 := by omega
  refine ⟨⟨y, by exact_mod_cast h'⟩, ?_⟩
  change (y:ℤ) - (n:ℤ)^4 = x
  omega

/-- Executable integer cofactor expansion. -/
def intDet : (r : ℕ) → Matrix (Fin r) (Fin r) ℤ → ℤ
  | 0, _ => 1
  | r+1, A => ∑ j : Fin (r+1),
      (-1) ^ (j : ℕ) * A 0 j * intDet r (A.submatrix Fin.succ j.succAbove)

lemma intDet_eq (A : Matrix (Fin r) (Fin r) ℤ) : intDet r A = A.det := by
  induction r with
  | zero => rw [intDet, Matrix.det_isEmpty]
  | succ r ih => simp only [intDet, Matrix.det_succ_row_zero, ih]

/-- Integer evaluation of the scaled difference of energies. -/
def intGap (Z : Matrix (Fin n) (Fin r) ℤ) (f : Fin r → Fin n) (x : Fin r → ℤ) : ℤ :=
  let a := Z.submatrix f id *ᵥ x
  let b := Z *ᵥ x
  (n:ℤ) * (a ⬝ᵥ a) - (b ⬝ᵥ b)

lemma intGap_eq (Z : Matrix (Fin n) (Fin r) ℤ) (e : Fin r ↪ Fin n) (x : Fin r → ℤ) :
    intGap Z e x = gap Z e x := rfl

/-- A bounded probe for each embedding. Quantifying over injective maps
gives an executable enumeration without choosing representatives. -/
def finiteGood (Z : Matrix (Fin n) (Fin r) ℤ) : Prop :=
  (∀ i j, |Z i j| ≤ (n:ℤ)^4) ∧ intDet r (Zᵀ * Z) ≠ 0 ∧
  ∀ f : Fin r → Fin n, Function.Injective f → ∃ a : Fin r → Entry n,
    2 * intGap Z f (fun j => decode (a j)) ≤ -(n:ℤ)^15

instance (Z : Matrix (Fin n) (Fin r) ℤ) : Decidable (finiteGood Z) := by
  unfold finiteGood
  infer_instance

theorem finiteGood_iff (Z : Matrix (Fin n) (Fin r) ℤ) : finiteGood Z ↔ good Z := by
  unfold finiteGood
  rw [intDet_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h e
    obtain ⟨a,ha⟩ := h e e.injective
    exact ⟨_, fun j => decode_bound (a j), ha⟩
  · intro h f hf
    obtain ⟨v,hv,hg⟩ := h ⟨f,hf⟩
    choose a ha using fun j => encode (v j) (hv j)
    exact ⟨a, by simp only [ha]; exact hg⟩

instance (Z : Matrix (Fin n) (Fin r) ℤ) : Decidable (good Z) :=
  decidable_of_iff _ (finiteGood_iff Z)

abbrev Code (n r : ℕ) := Fin n → Fin r → Entry n

def matrix (A : Code n r) : Matrix (Fin n) (Fin r) ℤ :=
  Matrix.of (fun i j => decode (A i j))

theorem represent {Z : Matrix (Fin n) (Fin r) ℤ} (h : good Z) : ∃ A : Code n r, matrix A = Z := by
  choose A hA using fun i j => encode (Z i j) (h.1 i j)
  exact ⟨A, Matrix.ext (fun i j => hA i j)⟩

def test (n r : ℕ) : Bool := decide (∃ A : Code n r, good (matrix A))

theorem test_iff (n r : ℕ) :
    test n r = true ↔ ∃ Z : Matrix (Fin n) (Fin r) ℤ, good Z := by
  rw [test, decide_eq_true_eq]
  refine ⟨fun ⟨_,h⟩ => ⟨_,h⟩, ?_⟩
  rintro ⟨Z,h⟩
  obtain ⟨A,rfl⟩ := represent h
  exact ⟨A,h⟩

def sparseTest (n r k : ℕ) : Bool := decide (∃ A : Code n r,
  (univ.image (fun i => matrix A i)).card ≤ k ∧ good (matrix A))

theorem sparseTest_iff (n r k : ℕ) :
    sparseTest n r k = true ↔
    ∃ Z : Matrix (Fin n) (Fin r) ℤ, good Z ∧ (Set.range Z).ncard ≤ k := by
  have hcard (A : Code n r) :
      (univ.image (fun i => matrix A i)).card = (Set.range (matrix A)).ncard := by
    rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]
  rw [sparseTest,decide_eq_true_eq]
  simp only [hcard]
  refine ⟨fun ⟨A,hk,h⟩ => ⟨matrix A,h,hk⟩, ?_⟩
  rintro ⟨Z,h,hk⟩
  obtain ⟨A,rfl⟩ := represent h
  exact ⟨A,hk,h⟩

instance decidableExistsGood (n r : ℕ) : Decidable (∃ Z : Matrix (Fin n) (Fin r) ℤ, good Z) :=
  decidable_of_iff _ (test_iff n r)

instance decidableExistsSparse (n r k : ℕ) :
    Decidable (∃ Z : Matrix (Fin n) (Fin r) ℤ, good Z ∧ (Set.range Z).ncard ≤ k) :=
  decidable_of_iff _ (sparseTest_iff n r k)

#print axioms test_iff
#print axioms sparseTest_iff
-- Interpreter smoke checks, independent of the proofs.
#guard !test 1 1
#guard !sparseTest 1 1 1
end RA18.Grid
