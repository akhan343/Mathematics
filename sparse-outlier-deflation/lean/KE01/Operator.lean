import KE01.Switch
import KE01.StackApplications

/-! A matrix denotes the linear map implemented by a kernel. Work is
measured on each input separately, even on bad sample paths. -/
noncomputable section
open Matrix Finset
namespace KE01.Recursive
open Switch Power
variable {m n r d t j L : ℕ} {u v : ℝ}

structure Code (n : ℕ) where
  mat : Mat n
  eval : Vec n → Work (Vec n)
  cost : ℕ

def Code.Valid (f : Code n) :=
  (∀ x, (f.eval x).val = f.mat *ᵥ x) ∧ (∀ x, (f.eval x).ops ≤ f.cost)

def terminal (M : Mat n) : Code n := ⟨M, dense M, 2*n^2⟩

theorem terminal_valid (M : Mat n) : (terminal M).Valid :=
  ⟨fun _ => rfl, fun _ => le_rfl⟩

def gram (J : Stack.Rect m n) (u : ℝ) : Code n :=
  ⟨primal J u, fun x =>
    let y := mv J x
    let z := mv Jᵀ y.val
    ⟨z.val + u • x, y.ops + z.ops + 2*n⟩, 4*nnz J + 2*n⟩

theorem gram_valid (J : Stack.Rect m n) (u : ℝ) : (gram J u).Valid := by
  constructor <;> intro x
  · simp [gram, primal, mv_val, add_mulVec, smul_mulVec, mulVec_mulVec]
  · simp only [gram, mv_ops, nnz_trans]; omega

def side (J : Stack.Rect m n) (u : ℝ) (q : Code n) : Code m :=
  ⟨changeSide J u q.mat, applySwitch J u q.eval, q.cost + 4*nnz J + 2*m + 1⟩

theorem side_valid (J : Stack.Rect m n) (hu : 0 < u) {q : Code n} (hq : q.Valid) :
    (side J u q).Valid := by
  constructor <;> intro x
  · exact (switch_kernel J hu _ hq.1 x).2.1
  · dsimp only [side]
    rw [(switch_kernel J hu _ hq.1 x).2.2]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hq.2 _) _) _) _

def theta (L : ℕ) : ℝ := 1/2^(200*L)

structure Scale (d L j : ℕ) (u : ℝ) : Prop where
  pos : 0 < d
  budget : 1 ≤ L
  trial : j ≤ L
  dim : d ≤ 2^L
  floor : scale d j ≤ u

theorem Scale.increase (h : Scale d L j u) (huv : u ≤ v) : Scale d L j v :=
  ⟨h.pos, h.budget, h.trial, h.dim, h.floor.trans huv⟩

theorem Scale.positive (h : Scale d L j u) : 0 < u := (scale_pos h.pos j).trans_le h.floor

theorem side_accurate {J : Stack.Rect m n} {q : Code n}
    (hs : Scale d L j u) (hb : SizeBound J d)
    (hq : Accurate (primal J u) q.mat (theta L)) :
    Accurate (dual J u) (side J u q).mat (1/4) :=
  (both_quarter hs.pos hs.budget hs.trial hs.dim hs.floor hb).1 _ hq

theorem back_accurate {J : Stack.Rect m n} {q : Code m}
    (hs : Scale d L j u) (hb : SizeBound J d)
    (hq : Accurate (dual J u) q.mat (theta L)) :
    Accurate (primal J u) (side Jᵀ u q).mat (1/4) :=
  (both_quarter hs.pos hs.budget hs.trial hs.dim hs.floor hb).2 _ hq

theorem primal_form (J : Stack.Rect m n) (u : ℝ) (x : Vec n) :
    x ⬝ᵥ (primal J u *ᵥ x) = Stack.ridge J u x := by
  rw [← dual_transpose, dual_form, transpose_transpose]
  rfl

theorem primal_eq (A : Mat n) (u : ℝ) : primal A u = KE01.ridge A u := add_comm _ _


/-- Comparison in the direction needed when the stored inverse is for H. -/
def Pair (G H : Mat n) (g : ℝ) :=
  ∀ x, x ⬝ᵥ (G *ᵥ x) ≤ 128 * (x ⬝ᵥ (H *ᵥ x)) ∧
    x ⬝ᵥ (H *ᵥ x) ≤ 128 * g * (x ⬝ᵥ (G *ᵥ x))

theorem pair_of_ridge {A : Stack.Rect m n} {B : Stack.Rect r n}
    (_hu : 0 < u) (h : ∀ x, Stack.ridge A u x ≤ 91 * Stack.ridge B u x ∧
      Stack.ridge B u x ≤ 91 * Stack.ridge A u x) :
    Pair (primal A u) (primal B u) 1 := by
  intro x
  rw [primal_form, primal_form]
  have hx := h x
  unfold Stack.ridge at *
  constructor <;> linarith [len2_nonneg (A *ᵥ x), len2_nonneg (B *ᵥ x),
    mul_nonneg _hu.le (len2_nonneg x)]

theorem shift_pair {A : Stack.Rect m n} {B : Stack.Rect r n}
    (hu : 0 < u) (huv : u ≤ v) (h : ∀ x,
      Stack.ridge A v x ≤ 91 * Stack.ridge B v x ∧
      Stack.ridge B v x ≤ 91 * Stack.ridge A v x) :
    Pair (primal A u) (primal B v) (v/u) := by
  intro x
  rw [primal_form, primal_form]
  have hx := h x
  have hi := (pair_of_ridge (hu.trans_le huv) h) x
  rw [primal_form, primal_form] at hi
  unfold Stack.ridge at *
  constructor
  · linarith [mul_le_mul_of_nonneg_right huv (len2_nonneg x)]
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_right hi.2 hu.le,
    mul_le_mul_of_nonneg_right huv (len2_nonneg (A *ᵥ x))]


theorem dual_pair {F : Stack.Rect r n} {C : Stack.Rect r t}
    (hv : 0 < v) (h : ∀ z, Stack.ridge Fᵀ v z ≤ 3 * Stack.ridge Cᵀ v z ∧
      Stack.ridge Cᵀ v z ≤ 3 * Stack.ridge Fᵀ v z) :
    Pair (dual F v) (dual C v) 1 := by
  rw [← primal_transpose, ← primal_transpose]
  apply pair_of_ridge hv
  intro z
  have hz := h z
  unfold Stack.ridge at *
  constructor <;> linarith [len2_nonneg (Fᵀ *ᵥ z), len2_nonneg (Cᵀ *ᵥ z),
    mul_nonneg hv.le (len2_nonneg z)]

def Match (A : Stack.Rect m n) (F : Stack.Rect r n) (C : Stack.Rect r t) (u v : ℝ) :=
  Pair (primal A u) (primal F v) (v/u) ∧ Pair (dual F v) (dual C v) 1

theorem edge_match {s p : ℕ} {A D : Stack.Rect p n}
    {B : Stack.Rect m n} {F : Stack.Rect r n} {S : Stack.Rect s n} {T : Stack.Rect t n}
    (hu : 0 < u) (huv : u ≤ v)
    (hd : ∀ x, len2 ((A - D) *ᵥ x) ≤ 2*v*len2 x)
    (hB : Stack.Approx A B u) (hF : Stack.Approx D F v)
    (hc : Stack.Joint B F S u) (hT : Stack.Approx Fᵀ (F * Tᵀ)ᵀ v) :
    Match (B * Sᵀ) (F * Sᵀ) (F * Tᵀ) u v :=
  ⟨shift_pair hu huv (Stack.primal91 (hu.trans_le huv) huv hd hc hB hF),
    dual_pair (hu.trans_le huv) (Stack.dual huv hc hT)⟩


theorem raw_match {A D : Mat n} {B : Stack.Rect r n} {C : Stack.Rect r t}
    (hu : 0 < u) (hd : ∀ x, len2 ((A - D) *ᵥ x) ≤ 2*u*len2 x)
    (hB : Stack.Approx D B u) (hC : Stack.Approx Bᵀ Cᵀ u) :
    Match A B C u u := by
  constructor
  · rw [div_self hu.ne']
    apply pair_of_ridge hu
    intro x
    have hm := Stack.mask_compare hd x
    have hs := hB x
    unfold Stack.ridge at *
    constructor <;> linarith [len2_nonneg (A *ᵥ x), len2_nonneg (B *ᵥ x),
      mul_nonneg hu.le (len2_nonneg x)]
  · apply dual_pair hu
    intro z
    have hz := hC z
    unfold Stack.ridge at *
    constructor <;> linarith [len2_nonneg (Cᵀ *ᵥ z), len2_nonneg (Bᵀ *ᵥ z),
      mul_nonneg hu.le (len2_nonneg z)]

/-- Quadratic cost of a dense stored inverse once each terminal
sample has passed the size check. -/
def exact (J : Stack.Rect m n) (u : ℝ) : Code n := terminal (primal J u)⁻¹

theorem exact_valid (J : Stack.Rect m n) (hu : 0 < u) (L : ℕ) :
    (exact J u).Valid ∧ Accurate (primal J u) (exact J u).mat (theta L) ∧
    (exact J u).cost = 2*n^2 := by
  have hp := (primal_pos J hu).inv
  refine ⟨terminal_valid _, ⟨(Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq, ?_⟩, rfl⟩
  intro x
  dsimp only [exact, terminal]
  rw [sub_self, zero_mulVec, dotProduct_zero, abs_zero]
  exact mul_nonneg (by unfold theta; positivity) (by
    simpa using hp.posSemidef.dotProduct_mulVec_nonneg x)

end KE01.Recursive
