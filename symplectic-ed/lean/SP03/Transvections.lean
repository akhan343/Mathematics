module
public import SP03.Equations
public import Mathlib.Tactic.Ring

/-! Symplectic transvections. A column can be matched using at most two
transvections while fixing every column on which the two matrices agree. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix
variable {m : ℕ}

abbrev Vec (m : ℕ) := Idx m → ℂ
def form (x y : Vec m) : ℂ := x ⬝ᵥ (std m ℂ *ᵥ y)

theorem form_flip (x y : Vec m) : form x y = -form y x := by
  unfold form
  rw [dotProduct_mulVec, ← mulVec_transpose, std_transpose, neg_mulVec,
    neg_dotProduct, dotProduct_comm]

@[simp] theorem form_self (x : Vec m) : form x x = 0 :=
  add_self_eq_zero.mp (by rw [← eq_neg_iff_add_eq_zero]; exact form_flip x x)

theorem form_add_left (x y z : Vec m) : form (x + y) z = form x z + form y z :=
  add_dotProduct _ _ _
theorem form_add_right (x y z : Vec m) : form x (y + z) = form x y + form x z := by
  rw [form, mulVec_add, dotProduct_add]; rfl
theorem form_sub_left (x y z : Vec m) : form (x - y) z = form x z - form y z :=
  sub_dotProduct _ _ _
theorem form_smul_left (c : ℂ) (x y : Vec m) : form (c • x) y = c * form x y :=
  smul_dotProduct c _ _
theorem form_smul_right (c : ℂ) (x y : Vec m) : form x (c • y) = c * form x y := by
  rw [form, mulVec_smul, dotProduct_smul]; rfl

variable {A B : ComplexMat m}
theorem sp_columns : Sp A ↔ ∀ i j, form (A.col i) (A.col j) = std m ℂ i j := by
  have eq (i j : Idx m) : form (A.col i) (A.col j) = (Aᵀ * std m ℂ * A) i j := by
    rw [Matrix.mul_assoc]
    rfl
  simp_rw [eq]
  exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => Matrix.ext h⟩

theorem form_separates (s : Sp A) {x y : Vec m}
    (h : ∀ j, form (A.col j) x = form (A.col j) y) : x = y := by
  have e : Aᵀ *ᵥ (std m ℂ *ᵥ x) = Aᵀ *ᵥ (std m ℂ *ᵥ y) := funext h
  have r := congrArg (fun v => (A * std m ℂ) *ᵥ v) e
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, sp_reverse s, std_square, neg_mulVec,
    one_mulVec, neg_inj] using r

def slide (A : ComplexMat m) (w : Vec m) (c : ℂ) : ComplexMat m :=
  Matrix.of fun i j => (A.col j + (c * form w (A.col j)) • w) i

theorem slide_col (A : ComplexMat m) (w : Vec m) (c : ℂ) (j : Idx m) :
    (slide A w c).col j = A.col j + (c * form w (A.col j)) • w := rfl

@[simp] theorem slide_zero (A : ComplexMat m) (w : Vec m) : slide A w 0 = A := by
  ext i j
  simp [slide]

theorem slide_sp (s : Sp A) (w : Vec m) (c : ℂ) : Sp (slide A w c) := by
  apply sp_columns.mpr
  intro i j
  rw [slide_col, slide_col, form_add_left, form_add_right, form_smul_right,
    form_smul_left, form_add_right, form_smul_right, form_self, form_flip (A.col i) w,
    sp_columns.mp s]
  ring


def fixesCommon (A B : ComplexMat m) (w : Vec m) :=
  ∀ k, A.col k = B.col k → form w (A.col k) = 0

theorem difference_fixes (a : Sp A) (b : Sp B) (j : Idx m) :
    fixesCommon A B (B.col j - A.col j) := by
  intro k h
  rw [form_sub_left, sp_columns.mp a, h, sp_columns.mp b, sub_self]

theorem find_direction (a : Sp A) (b : Sp B) (i : Idx m) (ne : A.col i ≠ B.col i) :
    ∃ w, fixesCommon A B w ∧ form w (A.col i) ≠ 0 ∧ form w (B.col i) ≠ 0 := by
  have e₁ : ∃ j, form (B.col j - A.col j) (A.col i) ≠ 0 := by
    by_contra! h
    apply ne
    apply form_separates b
    intro j
    have hh := h j
    rw [form_sub_left, sp_columns.mp a] at hh
    rw [sp_columns.mp b]
    exact sub_eq_zero.mp hh
  have e₂ : ∃ k, form (B.col k - A.col k) (B.col i) ≠ 0 := by
    by_contra! h
    apply ne
    apply form_separates a
    intro k
    rw [sp_columns.mp a]
    have hh := h k
    rw [form_sub_left, sp_columns.mp b] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨j, hj⟩ := e₁
  obtain ⟨k, hk⟩ := e₂
  by_cases p : form (B.col j - A.col j) (B.col i) = 0
  · by_cases q : form (B.col k - A.col k) (A.col i) = 0
    · refine ⟨(B.col j - A.col j) + (B.col k - A.col k), ?_, ?_, ?_⟩
      · intro l h
        rw [form_add_left, difference_fixes a b j l h, difference_fixes a b k l h, add_zero]
      · rwa [form_add_left, q, add_zero]
      · rwa [form_add_left, p, zero_add]
    · exact ⟨_, difference_fixes a b k, q, hk⟩
  · exact ⟨_, difference_fixes a b j, hj, p⟩

variable (P : ComplexMat m → Prop)
    (step : ∀ A, Sp A → P A → ∀ w c, P (slide A w c))

include step in
theorem align_direct (a : Sp A) (b : Sp B) (pa : P A) (i : Idx m)
    (ne : form (B.col i) (A.col i) ≠ 0) :
    ∃ C, Sp C ∧ P C ∧ C.col i = B.col i ∧ ∀ j, A.col j = B.col j → C.col j = B.col j := by
  let d := B.col i - A.col i
  let c := (form d (A.col i))⁻¹
  refine ⟨slide A d c, slide_sp a d c, step A a pa d c, ?_, ?_⟩
  · have h : form d (A.col i) ≠ 0 := by rwa [show d = _ from rfl, form_sub_left,form_self,sub_zero]
    rw [slide_col, inv_mul_cancel₀ h, one_smul]
    exact add_sub_cancel _ _
  · intro k hk
    rw [slide_col, difference_fixes a b i k hk, mul_zero, zero_smul, add_zero, hk]

include step in
theorem align_column (a : Sp A) (b : Sp B) (pa : P A) (i : Idx m) :
    ∃ C, Sp C ∧ P C ∧ C.col i = B.col i ∧ ∀ j, A.col j = B.col j → C.col j = B.col j := by
  by_cases h : A.col i = B.col i
  · exact ⟨A, a, pa, h, fun _ e => e⟩
  by_cases z : form (B.col i) (A.col i) = 0
  · obtain ⟨w, fix, l, r⟩ := find_direction a b i h
    have nz : form (B.col i) ((slide A w 1).col i) ≠ 0 := by
      rw [slide_col, form_add_right, form_smul_right, z, zero_add, one_mul, form_flip (B.col i)]
      exact mul_ne_zero l (neg_ne_zero.mpr r)
    obtain ⟨C, s, p, e, keep⟩ :=
      align_direct P step (slide_sp a w 1) b (step A a pa w 1) i nz
    refine ⟨C, s, p, e, fun j hj => keep j ?_⟩
    rw [slide_col, fix j hj, mul_zero, zero_smul, add_zero, hj]
  · exact align_direct P step a b pa i z

include step in
/-- Induction from any one symplectic matrix via elementary transvections. -/
theorem transvection_induction (a : Sp A) (b : Sp B) (pa : P A) : P B := by
  have go (S : Finset (Idx m)) : ∃ C, Sp C ∧ P C ∧ ∀ j ∈ S, C.col j = B.col j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨A, a, pa, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨C, c, pc, agree⟩ := ih
      obtain ⟨D, d, pd, e, keep⟩ := align_column P step c b pc i
      refine ⟨D, d, pd, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact e
      · exact keep j (agree j hj)
  obtain ⟨C, _, pc, h⟩ := go Finset.univ
  have eq : C = B := Matrix.ext fun i j => congrFun (h j (Finset.mem_univ j)) i
  exact eq ▸ pc

end SP03
end
