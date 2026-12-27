module
public import Mathlib.Tactic
public import Mathlib.Basic.Sign.Basic

/-! Polynomial expressions, sign decisions and univariate expressions.
The syntax carries no real numbers. Only its semantics needs ℝ. -/
@[expose] public section
namespace MF25.QE
open Polynomial

inductive E (σ : Type)
  | int : ℤ → E σ
  | var : σ → E σ
  | add : E σ → E σ → E σ
  | neg : E σ → E σ
  | mul : E σ → E σ → E σ

inductive U (σ : Type)
  | C : E σ → U σ
  | X : U σ
  | add : U σ → U σ → U σ
  | neg : U σ → U σ
  | mul : U σ → U σ → U σ
  | deriv : U σ → U σ

inductive Tree (σ α : Type)
  | leaf : α → Tree σ α
  | branch : E σ → (SignType → Tree σ α) → Tree σ α

variable {σ α β : Type}
namespace Tree

def bind : Tree σ α → (α → Tree σ β) → Tree σ β
  | .leaf a, f => f a
  | .branch p k, f => .branch p fun s => bind (k s) f

instance : Monad (Tree σ) where
  pure := Tree.leaf
  bind := Tree.bind

end Tree

namespace E
instance : Zero (E σ) := ⟨.int 0⟩
instance : One (E σ) := ⟨.int 1⟩
instance : Add (E σ) := ⟨.add⟩
instance : Mul (E σ) := ⟨.mul⟩
instance : Neg (E σ) := ⟨.neg⟩
instance : Sub (E σ) := ⟨fun a b => a + -b⟩

@[simp] noncomputable def eval (v : σ → ℝ) : E σ → ℝ
  | .int z => z
  | .var i => v i
  | .add a b => eval v a + eval v b
  | .neg a => -eval v a
  | .mul a b => eval v a * eval v b

variable (v : σ → ℝ) (a b : E σ)
@[simp] theorem eval_zero : eval v 0 = 0 := by change eval v (.int 0) = _; simp
@[simp] theorem eval_one : eval v 1 = 1 := by change eval v (.int 1) = _; simp
@[simp] theorem eval_add : eval v (a+b) = eval v a + eval v b := by rw [show a+b = .add a b from rfl,eval]
@[simp] theorem eval_mul : eval v (a*b) = eval v a * eval v b := by rw [show a*b = .mul a b from rfl,eval]
@[simp] theorem eval_neg : eval v (-a) = -eval v a := by rw [show -a = .neg a from rfl,eval]
@[simp] theorem eval_sub : eval v (a-b) = eval v a - eval v b := by
  rw [show a-b = a + -b from rfl,eval_add,eval_neg,sub_eq_add_neg]
end E

namespace U
instance : Zero (U σ) := ⟨.C 0⟩
instance : One (U σ) := ⟨.C 1⟩
instance : Add (U σ) := ⟨.add⟩
instance : Mul (U σ) := ⟨.mul⟩
instance : Neg (U σ) := ⟨.neg⟩
instance : Sub (U σ) := ⟨fun a b => a + -b⟩

@[simp] noncomputable def eval (v : σ → ℝ) : U σ → ℝ[X]
  | .C e => Polynomial.C (e.eval v)
  | .X => Polynomial.X
  | .add a b => eval v a + eval v b
  | .neg a => -eval v a
  | .mul a b => eval v a * eval v b
  | .deriv a => derivative (eval v a)

variable (v : σ → ℝ) (a b : U σ)
@[simp] theorem eval_zero : eval v 0 = 0 := by change eval v (.C 0) = _; simp
@[simp] theorem eval_one : eval v 1 = 1 := by change eval v (.C 1) = _; simp
@[simp] theorem eval_add : eval v (a+b) = eval v a + eval v b := by rw [show a+b = .add a b from rfl,eval]
@[simp] theorem eval_mul : eval v (a*b) = eval v a * eval v b := by rw [show a*b = .mul a b from rfl,eval]
@[simp] theorem eval_neg : eval v (-a) = -eval v a := by rw [show -a = .neg a from rfl,eval]
@[simp] theorem eval_sub : eval v (a-b) = eval v a - eval v b := by
  rw [show a-b = a + -b from rfl,eval_add,eval_neg,sub_eq_add_neg]
end U

namespace Tree
@[simp] noncomputable def eval (v : σ → ℝ) : Tree σ α → α
  | .leaf a => a
  | .branch p f => eval v (f (SignType.sign (p.eval v)))

variable (v : σ → ℝ) (t : Tree σ α) (f : α → Tree σ β)
@[simp] theorem eval_bind : eval v (t.bind f) = eval v (f (eval v t)) := by
  induction t with
  | leaf a => simp [bind]
  | branch e k ih => simp [bind,ih]
@[simp] theorem eval_mbind : eval v (t >>= f) = eval v (f (eval v t)) := eval_bind v t f
@[simp] theorem eval_pure (a : α) : eval v (pure a) = a := by change eval v (.leaf a) = a; simp
@[simp] theorem eval_map (g : α → β) : eval v (g <$> t) = g (eval v t) := by
  change eval v (t.bind fun x => .leaf (g x)) = _
  simp
end Tree
end MF25.QE
