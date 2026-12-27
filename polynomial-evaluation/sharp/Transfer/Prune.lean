module
public import Transfer.Coeff

/-! Fold constant arithmetic, erase neutral elements, and evaluate
constant sign branches before enumerating paths. -/
@[expose] public section
namespace MF25.QE
variable {σ α : Type}
namespace E
def plus : E σ → E σ → E σ
  | .int a, .int b => .int (a+b)
  | .int a, b => if a = 0 then b else .add (.int a) b
  | a, .int b => if b = 0 then a else .add a (.int b)
  | a,b => .add a b

def times : E σ → E σ → E σ
  | .int a, .int b => .int (a*b)
  | .int a,b => if a = 0 then 0 else if a = 1 then b else .mul (.int a) b
  | a,.int b => if b = 0 then 0 else if b = 1 then a else .mul a (.int b)
  | a,b => .mul a b

def minus : E σ → E σ
  | .int a => .int (-a)
  | .neg a => a
  | a => .neg a

@[simp] theorem eval_plus (v : σ → ℝ) (a b : E σ) :
    eval v (plus a b) = eval v a + eval v b := by
  unfold plus; split <;> (try split_ifs) <;> simp_all

@[simp] theorem eval_times (v : σ → ℝ) (a b : E σ) :
    eval v (times a b) = eval v a * eval v b := by
  unfold times; split <;> (try split_ifs) <;> simp_all

@[simp] theorem eval_minus (v : σ → ℝ) (a : E σ) :
    eval v (minus a) = -eval v a := by cases a <;> simp [minus]

def fold : E σ → E σ
  | .int a => .int a
  | .var i => .var i
  | .add a b => plus (fold a) (fold b)
  | .mul a b => times (fold a) (fold b)
  | .neg a => minus (fold a)

@[simp] theorem eval_fold (v : σ → ℝ) (a : E σ) : eval v a.fold = eval v a := by
  induction a <;> simp_all [fold]
end E

def Tree.test : E σ → (SignType → Tree σ α) → Tree σ α
  | .int a,k => k (SignType.sign a)
  | p,k => .branch p k

@[simp] theorem Tree.eval_test (v : σ → ℝ) (p : E σ) (k : SignType → Tree σ α) :
    Tree.eval v (test p k) = Tree.eval v (k (SignType.sign (E.eval v p))) := by
  cases p <;> simp [test,sign_intCast]

def Tree.trim : Tree σ α → Tree σ α
  | .leaf b => .leaf b
  | .branch p k => Tree.test p.fold (fun s => trim (k s))

@[simp] theorem Tree.eval_trim (v : σ → ℝ) (t : Tree σ α) : eval v t.trim = eval v t := by
  induction t <;> simp_all [trim]
end MF25.QE
