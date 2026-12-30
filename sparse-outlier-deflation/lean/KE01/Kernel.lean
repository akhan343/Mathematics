import KE01.Deflation

/-!
Arithmetic after preprocessing. A record pairs the result of a straight-line
kernel with its field-operation charge. Each reduction starts its sum at zero.
A zero divisor is tested and the result is set to zero. Reserve one division
slot even in this case, as at a stationary CG iterate.
-/
noncomputable section
open Matrix Finset MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
namespace KE01
variable {n r : ℕ}

structure Work (α : Type) where
  val : α
  ops : ℕ

def nnz (A : Matrix (Fin n) (Fin r) ℝ) := ∑ i, rowWidth A i

theorem nnz_trans (A : Matrix (Fin n) (Fin r) ℝ) : nnz Aᵀ = nnz A := by
  have count {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp
  simp only [nnz, rowWidth, transpose_apply, count]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact count _

theorem nnz_bound {w : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (h : ∀ i, rowWidth A i ≤ w) : nnz A ≤ n*w :=
  (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq (by simp)

/-- Entries specified by a finite set of column indices per row and their
values. Zero outside the stored coordinates. -/
structure Coordinates (n r : ℕ) where
  slot : Fin n → Finset (Fin r)
  value : (i : Fin n) → (j : Fin r) → j ∈ slot i → ℝ

def Coordinates.mat (c : Coordinates n r) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j => if h : j ∈ c.slot i then c.value i j h else 0

def encode (A : Matrix (Fin n) (Fin r) ℝ) : Coordinates n r :=
  ⟨fun i => univ.filter fun j => A i j ≠ 0, fun i j _ => A i j⟩

@[simp] theorem encode_mat (A : Matrix (Fin n) (Fin r) ℝ) : (encode A).mat = A := by
  ext i j
  by_cases h : A i j = 0 <;> simp [Coordinates.mat, encode, h]

def Coordinates.apply (c : Coordinates n r) (x : Vec r) : Work (Vec n) :=
  ⟨fun i => ∑ j ∈ c.slot i, c.mat i j * x j, 2 * ∑ i, (c.slot i).card⟩

theorem Coordinates.apply_spec (c : Coordinates n r) (x : Vec r) :
    (c.apply x).val = c.mat *ᵥ x := by
  funext i
  exact sum_subset (subset_univ _) fun j _ h => by simp [Coordinates.mat, h]

/-- Use the canonical support representation of an already stored matrix.
Encoding is a mathematical specification, not a scan of all positions. -/
def mv (A : Matrix (Fin n) (Fin r) ℝ) (x : Vec r) := (encode A).apply x

@[simp] theorem mv_val (A : Matrix (Fin n) (Fin r) ℝ) (x : Vec r) :
    (mv A x).val = A *ᵥ x := by rw [mv, Coordinates.apply_spec, encode_mat]

@[simp] theorem mv_ops (A : Matrix (Fin n) (Fin r) ℝ) (x : Vec r) :
    (mv A x).ops = 2 * nnz A := rfl

def dense (K : Mat r) (x : Vec r) : Work (Vec r) := ⟨K *ᵥ x, 2*r^2⟩

/-- G and Gᵀ are both sparse. K and the reciprocal a are precomputed. -/
def correction (G : Matrix (Fin r) (Fin n) ℝ) (K : Mat r) (a : ℝ) (x : Vec n) :
    Work (Vec n) :=
  let u := mv G x
  let v := dense K u.val
  let w := mv Gᵀ v.val
  ⟨a • (x - w.val), u.ops + v.ops + w.ops + 2*n⟩

def recover (A : Mat n) (G : Matrix (Fin r) (Fin n) ℝ) (K : Mat r)
    (a : ℝ) (x : Vec n) : Work (Vec n) :=
  let u := mv Aᵀ x
  let v := correction G K a u.val
  ⟨v.val, u.ops + v.ops⟩

def quotient (x y : ℝ) : ℝ := if y = 0 then 0 else x/y

@[simp] theorem quotient_div (x y : ℝ) : quotient x y = x/y := by
  by_cases h : y = 0 <;> simp [quotient, h]

def cgNext (A : Mat n) (G : Matrix (Fin r) (Fin n) ℝ) (K : Mat r)
    (a : ℝ) (s : State n) : Work (State n) :=
  let u := recover A G K a s.d
  let v := mv A u.val
  let q := len2 s.r
  let α := quotient q (s.d ⬝ᵥ v.val)
  let w := s.r - α • v.val
  ⟨⟨s.x + α • s.d, w, w + quotient (len2 w) q • s.d⟩, u.ops + v.ops + 12*n + 2⟩

def loop (A : Mat n) (G : Matrix (Fin r) (Fin n) ℝ) (K : Mat r)
    (a : ℝ) (b : Vec n) : ℕ → Work (State n)
  | 0 => ⟨⟨0, b, b⟩, 0⟩
  | t+1 =>
    let s := loop A G K a b t
    let u := cgNext A G K a s.val
    ⟨u.val, s.ops + u.ops⟩

def solve (A : Mat n) (G : Matrix (Fin r) (Fin n) ℝ) (K : Mat r)
    (a : ℝ) (b : Vec n) (t : ℕ) : Work (Vec n) :=
  let s := loop A G K a b t
  let x := recover A G K a s.val.x
  ⟨x.val, s.ops + x.ops⟩

variable {A L : Mat n} {F : Matrix (Fin n) (Fin r) ℝ}
  {G : Matrix (Fin r) (Fin n) ℝ} {β : ℝ}

theorem recover_spec (hL : L = F * G) (hβ : 0 < β) (x : Vec n) :
    (recover A G (coreMap β F G) β⁻¹ x).val = (ridge L β)⁻¹ *ᵥ (Aᵀ *ᵥ x) := by
  simp only [recover, correction, mv_val, dense, ridge, woodbury_apply hL hβ]

theorem loop_spec (hL : L = F * G) (hβ : 0 < β) (b : Vec n) (t : ℕ) :
    (loop A G (coreMap β F G) β⁻¹ b t).val =
      iterate (A * (ridge L β)⁻¹ * Aᵀ) b 0 t := by
  induction t with
  | zero => simp [loop, iterate, init]
  | succ t ih =>
    rw [loop]
    simp only [cgNext, ih, recover_spec hL hβ, mv_val, quotient_div, len2,
      iterate, Function.iterate_succ_apply', step, ← mulVec_mulVec]

theorem solve_spec (hL : L = F * G) (hβ : 0 < β) (b : Vec n) (t : ℕ) :
    (solve A G (coreMap β F G) β⁻¹ b t).val = dualSolve A (ridge L β) b t := by
  simp only [solve, loop_spec hL hβ, recover_spec hL hβ, dualSolve]

def workBound (n N w r t : ℕ) :=
  t * (4*N + 4*w + 2*r^2 + 14*n + 2) + 2*N + 4*w + 2*r^2 + 2*n

theorem solve_ops (K : Mat r) (a : ℝ) (b : Vec n) (t : ℕ) :
    (solve A G K a b t).ops = workBound n (nnz A) (nnz G) r t := by
  have hl : (loop A G K a b t).ops = t * (4*nnz A + 4*nnz G + 2*r^2 + 14*n + 2) := by
    induction t with
    | zero => simp [loop]
    | succ t ih =>
      rw [loop]
      simp only [ih, cgNext, recover, correction, dense, mv_ops, nnz_trans]
      ring
  simp only [solve, hl, recover, correction, dense, mv_ops, nnz_trans, workBound]
  ring

end KE01
