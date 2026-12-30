import KE01.FastInverse

/-! A decision-tree interface for the multiplication premise.
Leaves only copy operands. Indexing of registers is static at each node.
Every arithmetic gate creates one new register and pays one field operation.
The program can branch on comparisons. A zero denominator denotes a guarded
division returning zero, implementable by a comparison before division. -/
noncomputable section
namespace KE01.Arithmetic
variable {m t : ℕ} {ω C : ℝ}

inductive Operand (m t : ℕ)
  | left (i j : Fin m)
  | right (i j : Fin m)
  | saved (i : Fin t)
  | scalar (x : ℝ)

def read (A B : Mat m) (r : Fin t → ℝ) : Operand m t → ℝ
  | .left i j => A i j
  | .right i j => B i j
  | .saved i => r i
  | .scalar x => x

inductive Op
  | add | sub | mul | div

def operate (x y : ℝ) : Op → ℝ
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y

inductive Program (m : ℕ) : ℕ → Type
  | output {t : ℕ} (out : Fin m → Fin m → Operand m t) : Program m t
  | gate {t : ℕ} (op : Op) (x y : Operand m t) (rest : Program m (t+1)) : Program m t
  | test {t : ℕ} (x y : Operand m t) (yes no : Program m t) : Program m t

def run (A B : Mat m) : {t : ℕ} → Program m t → (Fin t → ℝ) → Work (Mat m)
  | _, .output out, r => ⟨Matrix.of fun i j => read A B r (out i j),0⟩
  | _, .gate op x y rest, r =>
    let v := operate (read A B r x) (read A B r y) op
    let w := run A B rest (Fin.cons v r)
    ⟨w.val,w.ops+1⟩
  | _, .test x y yes no, r =>
    if read A B r x ≤ read A B r y then run A B yes r else run A B no r

def eval (p : Program m 0) (A B : Mat m) := run A B p Fin.elim0

/-- An attained exponent with its uniform constant. Comparisons are free
in this field-operation premise. Straight-line algorithms need no tests. -/
structure Multiplication (ω C : ℝ) where
  program : (m : ℕ) → Program m 0
  correct : ∀ m, 0 < m → ∀ A B, (eval (program m) A B).val = A * B
  bound : ∀ m, 0 < m → ∀ A B, ((eval (program m) A B).ops:ℝ) ≤ C*(m:ℝ)^ω

def Multiplication.fast (f : Multiplication ω C) : Fast ω C where
  mul := fun {m} A B => eval (f.program m) A B
  spec := fun {m} h A B => ⟨f.correct m h A B, f.bound m h A B⟩

end KE01.Arithmetic
