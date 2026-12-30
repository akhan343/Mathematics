import KE01.Mask
import KE01.Uniform

/-! Peel thin columns and then thin rows of the surviving rectangle. -/
noncomputable section
open Matrix Finset
namespace KE01.Peel
variable {n a t : ℕ}

abbrev SetN (n : ℕ) := Finset (Fin n)
def cut (A : Mat n) (R C : SetN n) := colCut (restrictRows A R) C

theorem cut_apply (A : Mat n) (R C : SetN n) (i j : Fin n) :
    cut A R C i j = if i ∈ R ∧ j ∈ C then A i j else 0 := by
  by_cases hi : i ∈ R <;> by_cases hj : j ∈ C <;> simp [cut, colCut_apply, restrictRows, hi, hj]

/-- Every induced bipartite subgraph has at most a times as many edges as vertices. -/
def Density (A : Mat n) (a : ℕ) : Prop :=
  ∀ R C, nnz (cut A R C) ≤ a * (R.card + C.card)

variable (A : Mat n) (a : ℕ) (R C : SetN n)

def cols := C.filter fun j => 4*a < rowWidth (cut A R C)ᵀ j
def rows := R.filter fun i => 4*a < rowWidth (cut A R (cols A a R C)) i

theorem subCols : cols A a R C ⊆ C := filter_subset _ _
theorem subRows : rows A a R C ⊆ R := filter_subset _ _

theorem halving (ha : 1 ≤ a) (hd : Density A a) :
    2 * ((rows A a R C).card + (cols A a R C).card) ≤ R.card + C.card := by
  let Y := cols A a R C
  let X := rows A a R C
  have hc : Y.card * (4*a) ≤ a * (R.card + C.card) := calc
    _ = ∑ _j ∈ Y, 4*a := by simp
    _ ≤ ∑ j ∈ Y, rowWidth (cut A R C)ᵀ j := sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
    _ ≤ nnz (cut A R C)ᵀ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = nnz (cut A R C) := nnz_trans _
    _ ≤ _ := hd R C
  have hr : X.card * (4*a) ≤ a * (R.card + C.card) := calc
    _ = ∑ _i ∈ X, 4*a := by simp
    _ ≤ ∑ i ∈ X, rowWidth (cut A R Y) i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    _ ≤ nnz (cut A R Y) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ ≤ a * (R.card + Y.card) := hd R Y
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_le_card (subCols A a R C)) _)
  change 2 * (X.card + Y.card) ≤ _
  apply Nat.le_of_mul_le_mul_left _ ha
  linarith

theorem thinCols : Thin (cut A R (C \ cols A a R C)) (4*a) := by
  intro j
  by_cases hj : j ∈ C \ cols A a R C
  · have hu := mem_sdiff.mp hj
    have hb : rowWidth (cut A R C)ᵀ j ≤ 4*a :=
      le_of_not_gt fun h => hu.2 (mem_filter.mpr ⟨hu.1,h⟩)
    have he : (cut A R (C \ cols A a R C))ᵀ j = (cut A R C)ᵀ j := by
      funext i
      simp only [transpose_apply, cut_apply, hj, hu.1]
    unfold colsOf
    rw [he]
    exact hb
  · simp [colsOf, cut_apply, hj]

theorem thinRows :
    Thin (cut A (R \ rows A a R C) (cols A a R C))ᵀ (4*a) := by
  intro i
  rw [transpose_transpose]
  by_cases hi : i ∈ R \ rows A a R C
  · have hu := mem_sdiff.mp hi
    have hb : rowWidth (cut A R (cols A a R C)) i ≤ 4*a :=
      le_of_not_gt fun h => hu.2 (mem_filter.mpr ⟨hu.1,h⟩)
    have he : cut A (R \ rows A a R C) (cols A a R C) i = cut A R (cols A a R C) i := by
      funext j
      simp only [cut_apply, hi, hu.1]
    unfold colsOf
    rw [he]
    exact hb
  · simp [colsOf, cut_apply, hi]


theorem split_cut : cut A R C =
    cut A R (C \ cols A a R C) +
    (cut A (R \ rows A a R C) (cols A a R C) + cut A (rows A a R C) (cols A a R C)) := by
  ext i j
  have hx : i ∈ rows A a R C → i ∈ R := fun h => subRows A a R C h
  have hy : j ∈ cols A a R C → j ∈ C := fun h => subCols A a R C h
  simp only [Matrix.add_apply, cut_apply, mem_sdiff]
  by_cases hi : i ∈ rows A a R C
  · by_cases hj : j ∈ cols A a R C
    · simp [hi, hx hi, hj, hy hj]
    · simp [hi, hx hi, hj]
  · by_cases hj : j ∈ cols A a R C
    · simp [hi, hj, hy hj]
    · simp [hi, hj]

def run : (t : ℕ) → SetN n → SetN n → Plan n (2*t)
  | 0, _, _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  | t+1, I, J =>
    let X := rows A a I J
    let Y := cols A a I J
    let u := run t X Y
    ⟨Fin.cons I (Fin.cons (I \ X) u.rows),
      Fin.cons (J \ Y) (Fin.cons Y u.cols),
      Fin.cons false (Fin.cons true u.flip)⟩


theorem two_sum (m : ℕ) (f : Fin (2*(m+1)) → Mat n) :
    (∑ i, f i) = f 0 + (f (Fin.succ (0 : Fin (2*m+1))) +
      ∑ i : Fin (2*m), f i.succ.succ) :=
  (Fin.sum_univ_succ (n := 2*m+1) f).trans
    (congrArg (f 0 + ·) (Fin.sum_univ_succ (n := 2*m) (fun i => f i.succ)))

theorem run_spec (ha : 1 ≤ a) (hd : Density A a) (t : ℕ) (ht : R.card + C.card < 2^t) :
    let p := run A a t R C
    cut A R C = ∑ i, orient (p.flip i) (p.block A i) ∧ ∀ i, Thin (p.block A i) (4*a) := by
  induction t generalizing R C with
  | zero =>
    have h : R = ∅ := card_eq_zero.mp (by rw [pow_zero] at ht; omega)
    subst R
    dsimp only
    constructor
    · ext i j; simp [cut_apply]
    · exact fun i => Fin.elim0 i
  | succ t ih =>
    have hh := halving A a R C ha hd
    rw [pow_succ] at ht
    obtain ⟨he,hw⟩ := ih (rows A a R C) (cols A a R C) (by omega)
    dsimp only [run]
    constructor
    · rw [two_sum, split_cut, he]
      simp only [Plan.block, Fin.cons_zero, Fin.cons_succ, orient, Bool.false_eq_true,
        ↓reduceIte, transpose_transpose, cut, colCut]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Plan.block, Fin.cons_zero]
        exact thinCols A a R C
      refine Fin.cases ?_ (fun b => ?_) j
      · simp only [Plan.block, Fin.cons_zero, Fin.cons_succ]
        exact thinRows A a R C
      · simp only [Plan.block, Fin.cons_succ]
        exact hw b

theorem plan_valid (ha : 1 ≤ a) (hd : Density A a) (ht : 2*n < 2^t) :
    (run A a t univ univ).Valid A (4*a) := by
  have he : cut A univ univ = A := by ext; simp [cut_apply]
  have h := run_spec A a univ univ ha hd t (by simpa [two_mul] using ht)
  rw [he] at h
  exact h

end KE01.Peel
