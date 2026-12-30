import KE01.ScheduleSetup

/-! # Implicit power filters with a small dense Woodbury inverse

A rectangular routine includes both directions, their common cost bound
and a matrix denotation. The matrix fields are used only in specifications.
The setup forms a dense matrix of the sketch width using basis calls to
the implicit filter, then runs the verified cubic inverse. It never forms
the rectangular filter or a large Gram matrix. Costs are field-operation
counts in the same Work model as Recursive.Code. -/

noncomputable section
open Matrix Finset KE01.Stack KE01.Switch KE01.Recursive
namespace KE01.PowerApply

variable {m n r d : ℕ} {u : ℝ}

def filter (C : Rect m n) (R : Rect m r) (u : ℝ) (L : ℕ) :=
  ((16*u)⁻¹ • (C * Cᵀ))^(10*L) * R

def preconditioner (C : Rect m n) (F : Rect m r) (u : ℝ) :=
  u • (1 : Mat n) + Cᵀ * F * (primal F 1)⁻¹ * Fᵀ * C

def small (C : Rect m n) (F : Rect m r) (u : ℝ) :=
  u • primal F 1 + (Cᵀ * F)ᵀ * (Cᵀ * F)

theorem small_pos (C : Rect m n) (F : Rect m r) (hu : 0 < u) :
    (small C F u).PosDef := by
  apply ((primal_pos F zero_lt_one).smul hu).add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (Cᵀ * F)

theorem preconditioner_form (C : Rect m n) (F : Rect m r) (u : ℝ) :
    preconditioner C F u =
      u • (1 : Mat n) + (Cᵀ * F) * (primal F 1)⁻¹ * (Cᵀ * F)ᵀ := by
  simp only [preconditioner,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem preconditioner_pos (C : Rect m n) (F : Rect m r) (hu : 0 < u) :
    (preconditioner C F u).PosDef := by
  rw [preconditioner_form]
  apply (PosDef.one.smul hu).add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (primal_pos F zero_lt_one).inv.posSemidef.mul_mul_conjTranspose_same (Cᵀ * F)

/-- No full-rank assumption on either factor and no lower bound on
the sketch dimension are needed. -/
theorem woodbury (C : Rect m n) (F : Rect m r) (hu : 0 < u) :
    changeSide (Cᵀ * F) u (small C F u)⁻¹ = (preconditioner C F u)⁻¹ := by
  let J := Cᵀ * F
  let G := primal F 1
  have hg : IsUnit G.det := (isUnit_iff_isUnit_det _).mp (primal_pos F zero_lt_one).isUnit
  have hb := (isUnit_iff_isUnit_det _).mp (small_pos C F hu).isUnit
  have hp : preconditioner C F u * J = J * G⁻¹ * small C F u := by
    rw [preconditioner_form]
    change (u • (1 : Mat n) + J * G⁻¹ * Jᵀ) * J =
      J * G⁻¹ * (u • G + Jᵀ * J)
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_assoc J G⁻¹ G,nonsing_inv_mul G hg,Matrix.mul_one,Matrix.mul_assoc]
  symm
  apply Matrix.inv_eq_right_inv
  change preconditioner C F u * (u⁻¹ • (1 - J * (small C F u)⁻¹ * Jᵀ)) = 1
  rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,←Matrix.mul_assoc,hp,
    Matrix.mul_assoc _ (small C F u),mul_nonsing_inv _ hb,Matrix.mul_one,preconditioner_form]
  change u⁻¹ • (u • (1 : Mat n) + J * G⁻¹ * Jᵀ - J * G⁻¹ * Jᵀ) = 1
  rw [add_sub_cancel_right, inv_smul_smul₀ hu.ne']

/-- The transpose routine need not have the same actual cost as the
forward routine. Both directions are bounded on every input. -/
structure Pair (m r : ℕ) where
  mat : Rect m r
  fwd : Vec r → Work (Vec m)
  adj : Vec m → Work (Vec r)
  cost : ℕ

namespace Pair

structure Valid (R : Pair m r) : Prop where
  fwd : ∀ x, (R.fwd x).val = R.mat *ᵥ x
  adj : ∀ x, (R.adj x).val = R.matᵀ *ᵥ x
  fwd_ops : ∀ x, (R.fwd x).ops ≤ R.cost
  adj_ops : ∀ x, (R.adj x).ops ≤ R.cost

def sparse (C : Rect m n) : Pair m n := ⟨C, mv C, mv Cᵀ, 2*nnz C⟩

theorem sparse_valid (C : Rect m n) : (sparse C).Valid where
  fwd := mv_val _
  adj := mv_val _
  fwd_ops x := (mv_ops C x).le
  adj_ops x := by simp only [sparse,mv_ops,nnz_trans,le_refl]

def flip (R : Pair m r) : Pair r m := ⟨R.matᵀ,R.adj,R.fwd,R.cost⟩

theorem Valid.flip {R : Pair m r} (h : R.Valid) : R.flip.Valid where
  fwd := h.adj
  adj x := by simp only [Pair.flip,transpose_transpose,h.fwd]
  fwd_ops := h.adj_ops
  adj_ops := h.fwd_ops

def comp (U : Pair m n) (V : Pair n r) : Pair m r :=
  ⟨U.mat * V.mat,
    fun x =>
      let y := V.fwd x
      let z := U.fwd y.val
      ⟨z.val,y.ops + z.ops⟩,
    fun x =>
      let y := U.adj x
      let z := V.adj y.val
      ⟨z.val,y.ops + z.ops⟩,
    U.cost + V.cost⟩

theorem Valid.comp {U : Pair m n} {V : Pair n r} (h : U.Valid) (g : V.Valid) :
    (U.comp V).Valid where
  fwd x := by simp only [Pair.comp,h.fwd,g.fwd,mulVec_mulVec]
  adj x := by simp only [Pair.comp,h.adj,g.adj,mulVec_mulVec,transpose_mul]
  fwd_ops x := by
    dsimp only [Pair.comp]
    rw [add_comm]
    exact Nat.add_le_add (h.fwd_ops _) (g.fwd_ops _)
  adj_ops x := Nat.add_le_add (h.adj_ops _) (g.adj_ops _)

end Pair

/-- One application of the normalized Gram costs two sparse products,
one scalar multiplication, one reciprocal and m componentwise products.
We reserve the two scalar operations on every iteration. -/
def sweep (C : Rect m n) (u : ℝ) (x : Vec m) : ℕ → Work (Vec m)
  | 0 => ⟨x,0⟩
  | t+1 =>
    let y := sweep C u x t
    let z := mv Cᵀ y.val
    let w := mv C z.val
    ⟨(16*u)⁻¹ • w.val,y.ops + z.ops + w.ops + 2 + m⟩

theorem sweep_spec (C : Rect m n) (u : ℝ) (x : Vec m) (t : ℕ) :
    (sweep C u x t).val = ((16*u)⁻¹ • (C * Cᵀ))^t *ᵥ x ∧
    (sweep C u x t).ops = t*(4*nnz C + m + 2) := by
  induction t with
  | zero => simp [sweep]
  | succ t ih =>
    simp only [sweep,ih.1,ih.2,mv_val,mv_ops,nnz_trans]
    constructor
    · rw [pow_succ', ← mulVec_mulVec,smul_mulVec, ←mulVec_mulVec]
    · ring

def power (C : Rect m n) (u : ℝ) (L : ℕ) : Pair m m :=
  ⟨((16*u)⁻¹ • (C * Cᵀ))^(10*L), fun x => sweep C u x (10*L),
    fun x => sweep C u x (10*L), 10*L*(4*nnz C + m + 2)⟩

theorem power_valid (C : Rect m n) (u : ℝ) (L : ℕ) : (power C u L).Valid where
  fwd x := (sweep_spec C u x (10*L)).1
  adj x := by
    simp only [power,transpose_pow,transpose_smul,transpose_mul,transpose_transpose,
      (sweep_spec C u x (10*L)).1]
  fwd_ops x := (sweep_spec C u x (10*L)).2.le
  adj_ops x := (sweep_spec C u x (10*L)).2.le

def filtered (C : Rect m n) (R : Pair m r) (u : ℝ) (L : ℕ) :=
  (power C u L).comp R

theorem filtered_spec (C : Rect m n) (R : Pair m r) (u : ℝ) (L : ℕ)
    (hr : R.Valid) :
    (filtered C R u L).Valid ∧ (filtered C R u L).mat = filter C R.mat u L ∧
    (filtered C R u L).cost = 10*L*(4*nnz C + m + 2) + R.cost :=
  ⟨(power_valid C u L).comp hr,rfl,rfl⟩

/-- Apply uI + Fᵀ (uI + CCᵀ) F with exactly one call in each
direction to the filter, reusing the intermediate vector F x. -/
def smallCode (C : Rect m n) (F : Pair m r) (u : ℝ) : Code r :=
  ⟨small C F.mat u, fun x =>
    let y := F.fwd x
    let z := mv Cᵀ y.val
    let w := mv C z.val
    let t := F.adj (u • y.val + w.val)
    ⟨u • x + t.val, y.ops + z.ops + w.ops + 2*m + t.ops + 2*r⟩,
    2 * F.cost + 4*nnz C + 2*m + 2*r⟩

theorem smallCode_valid (C : Rect m n) (F : Pair m r) (u : ℝ) (h : F.Valid) :
    (smallCode C F u).Valid := by
  constructor
  · intro x
    simp only [smallCode,small,Switch.primal,h.fwd,h.adj,mv_val,one_smul,transpose_mul,
      transpose_transpose,add_mulVec,smul_mulVec,one_mulVec,←mulVec_mulVec,
      mulVec_add,mulVec_smul,smul_add]
    abel
  · intro x
    simp only [smallCode,mv_ops,nnz_trans]
    have h₁ := h.fwd_ops x
    have h₂ := h.adj_ops (u • (F.fwd x).val + (mv C (mv Cᵀ (F.fwd x).val).val).val)
    omega

/-- Compute the r columns independently, with one call per basis
vector. The resulting r-by-r matrix is the only matrix materialized
by these calls. -/
def columns (K : Code r) : Work (Mat r) :=
  let col := fun j => K.eval (Pi.single j 1)
  ⟨Matrix.of fun i j => (col j).val i, ∑ j, (col j).ops⟩

theorem columns_spec {K : Code r} (h : K.Valid) :
    (columns K).val = K.mat ∧ (columns K).ops ≤ r*K.cost := by
  constructor
  · ext i j
    simp only [columns,Matrix.of_apply,h.1,mulVec_single_one]
    rfl
  · refine (sum_le_sum (s := univ) (fun j _ => h.2 (Pi.single j 1))).trans_eq ?_
    simp

/-- Apply the Woodbury identity with the stored small inverse B. -/
def action (J : Pair n r) (B : Mat r) (u : ℝ) : Code n :=
  ⟨changeSide J.mat u B, fun x =>
    let y := J.adj x
    let z := dense B y.val
    let w := J.fwd z.val
    ⟨u⁻¹ • (x - w.val),y.ops + z.ops + w.ops + 2*n + 1⟩,
    2*J.cost + 2*r^2 + 2*n + 1⟩

theorem action_valid (J : Pair n r) (B : Mat r) (u : ℝ) (h : J.Valid) :
    (action J B u).Valid := by
  constructor
  · intro x
    simp only [action,dense,h.adj,h.fwd,changeSide,smul_mulVec,sub_mulVec,one_mulVec,
      ←mulVec_mulVec]
  · intro x
    simp only [action,dense]
    have h₁ := h.adj_ops x
    have h₂ := h.fwd_ops (B *ᵥ (J.adj x).val)
    omega

/-- Combine the implicit power filter, basis calls, verified cubic
inverse, and the two-directional Woodbury action. The small inverse
is computed once and shared by all applications. -/
def setup (C : Rect m n) (R : Pair m r) (u : ℝ) (L : ℕ) : Work (Code n) :=
  let F := filtered C R u L
  let H := columns (smallCode C F u)
  let K := Cubic.invert H.val
  ⟨action ((Pair.sparse C).flip.comp F) K.val u, H.ops + K.ops⟩

def cap (C : Rect m n) (R : Pair m r) (L : ℕ) :=
  128*(L+1)*(nnz C + m + n + R.cost + r^2 + 1)

/-- Exact application budget and a cost bound that separates out
the dense mixed-column inverse. -/
theorem setup_detail (C : Rect m n) (R : Pair m r) (L : ℕ)
    (hu : 0 < u) (hr : R.Valid) :
    let K := setup C R u L
    let s := 10*L*(4*nnz C + m + 2) + R.cost
    K.val.Valid ∧ K.val.mat = (preconditioner C (filter C R.mat u L) u)⁻¹ ∧
    K.val.cost = 2*(2*nnz C + s) + 2*r^2 + 2*n + 1 ∧
    K.ops ≤ r * (2*s + 4*nnz C + 2*m + 2*r) + Cubic.inverseCost r := by
  let F := filtered C R u L
  have hF : F.Valid := (filtered_spec C R u L hr).1
  have hJ := (Pair.sparse_valid C).flip.comp hF
  obtain ⟨hval,hops⟩ := columns_spec (smallCode_valid C F u hF)
  have he : (columns (smallCode C F u)).val = small C F.mat u := hval
  have hi : IsUnit (columns (smallCode C F u)).val := by
    rw [he]
    exact (small_pos C F.mat hu).isUnit
  obtain ⟨hK,hcost⟩ := Cubic.invert_correct hi
  refine ⟨action_valid _ _ _ hJ,?_,rfl,Nat.add_le_add hops hcost.le⟩
  change changeSide (Cᵀ * F.mat) u (Cubic.invert (columns (smallCode C F u)).val).val =
    (preconditioner C F.mat u)⁻¹
  rw [hK,he,woodbury C F.mat hu]

/-- The cap includes the full sparse filter, all calls to R and
Rᵀ, the dense inverse application, and vector and scalar operations.
The setup bound includes all r basis calls and cubic inversion even
for a rank-deficient sketch. -/
theorem setup_spec (C : Rect m n) (R : Pair m r) (L : ℕ)
    (hu : 0 < u) (hr : R.Valid) :
    let K := setup C R u L
    K.val.Valid ∧ K.val.mat = (preconditioner C (filter C R.mat u L) u)⁻¹ ∧
    K.val.cost ≤ cap C R L ∧ K.ops ≤ r * cap C R L := by
  obtain ⟨hv,he,ha,hb⟩ := setup_detail C R L hu hr
  refine ⟨hv,he,ha.trans_le ?_,hb.trans ?_⟩
  · unfold cap
    ring_nf
    omega
  · unfold cap Cubic.inverseCost Cubic.stepCost
    have hr2 : r^2 ≤ r^3 := by
      cases r with
      | zero => norm_num
      | succ r => exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    ring_nf
    omega

end KE01.PowerApply
