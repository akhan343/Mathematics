module
public import Transfer.LineCore
public import Transfer.Coeff

/-!
An executable reduction of one real quantifier to a finite tree of sign tests.
The procedure takes a symbolic Tarski query as input. Its correctness theorem
requires only pointwise correctness of this query under substitution.
-/

@[expose] public section
open Polynomial SignType TauCeti.SignDetermination
namespace MF25.QE
variable {σ α : Type} {n : ℕ}

namespace Line

/-- Collect a finite tuple of results of symbolic decisions. -/
def table : {m : ℕ} → (Fin m → Tree σ α) → Tree σ (Fin m → α)
  | 0, _ => pure Fin.elim0
  | m+1, f => do
    let a ← f 0
    let r ← table (m := m) (fun i => f i.succ)
    pure (Fin.cons (α := fun _ => α) a r)

@[simp] theorem eval_table (v : σ → ℝ) (f : Fin n → Tree σ α) :
    Tree.eval v (table f) = (fun i => Tree.eval v (f i)) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    rw [table]
    simp only [Tree.eval_mbind,Tree.eval_pure,ih]
    exact Fin.cons_self_tail (α := fun _ => α) (fun i => Tree.eval v (f i))

/-- Collect all queries indexed by exponent vectors in {0,1,2}^m. -/
def powers : {m : ℕ} → ((Fin m → Fin 3) → Tree σ α) → Tree σ ((Fin m → Fin 3) → α)
  | 0, f => do
    let a ← f Fin.elim0
    pure fun _ => a
  | m+1, f => do
    let r ← table (m := 3) (fun a => powers (m := m) fun e =>
      f (Fin.cons (α := fun _ => Fin 3) a e))
    pure fun e => r (e 0) (Fin.tail e)

@[simp] theorem eval_powers (v : σ → ℝ) (f : (Fin n → Fin 3) → Tree σ α) :
    Tree.eval v (powers f) = (fun e => Tree.eval v (f e)) := by
  induction n with
  | zero =>
    rw [powers]
    simp only [Tree.eval_mbind,Tree.eval_pure]
    funext e
    rw [show (Fin.elim0 : Fin 0 → Fin 3) = e by ext i; exact Fin.elim0 i]
  | succ m ih =>
    rw [powers]
    simp only [Tree.eval_mbind,Tree.eval_pure,eval_table,ih]
    funext e
    rw [Fin.cons_self_tail]

def times : {m : ℕ} → (Fin m → U σ) → U σ
  | 0, _ => 1
  | m+1, f => f 0 * times (m := m) (fun i => f i.succ)

@[simp] theorem eval_times (v : σ → ℝ) (f : Fin n → U σ) :
    U.eval v (times f) = ∏ i, U.eval v (f i) := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times,U.eval_mul,ih,Fin.prod_univ_succ]

def pow (p : U σ) : ℕ → U σ
  | 0 => 1
  | k+1 => pow p k * p

@[simp] theorem eval_pow (v : σ → ℝ) (p : U σ) (a : ℕ) :
    U.eval v (pow p a) = U.eval v p ^ a := by
  induction a with
  | zero => simp [pow]
  | succ k ih => rw [pow,U.eval_mul,ih,pow_succ]

/-- Exclude precisely the polynomials that vanish identically at this valuation. -/
def product (Q : Fin n → U σ) (h : Fin n → ℕ × SignType) : U σ :=
  times (fun i => if (h i).2 ≠ 0 then Q i else 1)

theorem eval_product (v : σ → ℝ) (Q : Fin n → U σ) :
    U.eval v (product Q (heads fun i => U.eval v (Q i))) =
      sampleProduct (fun i => U.eval v (Q i)) := by
  classical
  rw [product,eval_times,sampleProduct_def,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : U.eval v (Q i) = 0 <;> simp [heads, sign_eq_zero_iff, leadingCoeff_eq_zero, hi]

variable (query : U σ → U σ → Tree σ ℤ)
variable (hquery : ∀ v p q, Tree.eval v (query p q) =
  Polynomial.tarskiQuery (U.eval v p) (U.eval v q))

def root (p : U σ) (Q : Fin n → U σ) (g : (Fin n → SignType) → Bool) : Tree σ Bool := do
  let z ← powers (m := n) (fun e => query p (times (fun j => pow (Q j) (e j).val)))
  pure (anyRoot g z)

include hquery in
theorem eval_root (v : σ → ℝ) (p : U σ) (Q : Fin n → U σ)
    (g : (Fin n → SignType) → Bool) :
    Tree.eval v (root query p Q g) = true ↔
      ∃ x ∈ (U.eval v p).roots.toFinset, g (fun i => sign ((U.eval v (Q i)).eval x)) = true := by
  simp only [root,Tree.eval_mbind,Tree.eval_pure,eval_powers,hquery,eval_times,eval_pow]
  exact anyRoot_iff g (U.eval v p) (fun i => U.eval v (Q i))

/-- Short-circuit the second tree when the first test passes. -/
def either (a : Tree σ Bool) (b : Unit → Tree σ Bool) : Tree σ Bool :=
  a.bind fun z => if z then pure true else b ()

theorem eval_either (v : σ → ℝ) (a : Tree σ Bool) (b : Unit → Tree σ Bool) :
    Tree.eval v (either a b) = true ↔ Tree.eval v a = true ∨ Tree.eval v (b ()) = true := by
  simp only [either,Tree.eval_bind]
  cases Tree.eval v a <;> simp

end Line

open Line

/-- Eliminate one real variable by sampling the two tails, roots and critical points. -/
def generalLine (query : U σ → U σ → Tree σ ℤ) (Q : Fin n → U σ)
    (h : Fin n → ℕ × SignType) (g : (Fin n → SignType) → Bool) : Tree σ Bool :=
  let p := product Q h
  either (pure (g (fun i => left (h i)) || g (fun i => (h i).2))) fun _ =>
    either (root query p Q g) fun _ => root query (.deriv p) Q g

theorem eval_generalLine (query : U σ → U σ → Tree σ ℤ)
    (hquery : ∀ v p q, Tree.eval v (query p q) =
      Polynomial.tarskiQuery (U.eval v p) (U.eval v q))
    (v : σ → ℝ) (Q : Fin n → U σ) (g : (Fin n → SignType) → Bool) :
    Tree.eval v (generalLine query Q (heads fun i => U.eval v (Q i)) g) = true ↔
      ∃ x : ℝ, g (fun i => sign ((U.eval v (Q i)).eval x)) = true := by
  simp only [generalLine,Tree.eval_pure,eval_either,Bool.or_eq_true,or_assoc,
    eval_root query hquery,U.eval,eval_product]
  exact wholeLine (fun i => U.eval v (Q i)) g

end MF25.QE
