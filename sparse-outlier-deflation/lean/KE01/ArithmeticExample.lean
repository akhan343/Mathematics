import KE01.Arithmetic
/-! # An explicit program witnessing the multiplication premise

For each triple of indices one multiplication and one addition update
the output accumulator for its first two indices. The order of triples
and the map of register names are fixed before the operands are known.
No test or guarded division is needed. -/

open Matrix Finset KE01 KE01.Arithmetic
noncomputable section
namespace KE01.Arithmetic.Example
variable {m t : ℕ}

def move : Operand m t → Operand m (t+1)
  | .left i j => .left i j
  | .right i j => .right i j
  | .saved i => .saved i.succ
  | .scalar x => .scalar x

theorem read_move (A B : Mat m) (r : Fin t → ℝ) (x : ℝ) (a : Operand m t) :
    Arithmetic.read A B (Fin.cons x r) (move a) = Arithmetic.read A B r a := by
  cases a <;> simp [move,Arithmetic.read]

abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m
abbrev Dest (m t : ℕ) := Fin m → Fin m → Operand m t

def put (a : Triple m) (d : Dest m t) : Dest m (t+2) := fun i j =>
  if i = a.1 ∧ j = a.2.1 then .saved 0 else move (move (d i j))

def code : List (Triple m) → {t : ℕ} → Dest m t → Program m t
  | [], _, d => .output d
  | a::xs, _, d =>
    .gate .mul (.left a.1 a.2.2) (.right a.2.2 a.2.1)
      (.gate .add (.saved 0) (move (d a.1 a.2.1)) (code xs (put a d)))

def val (A B : Mat m) (i j : Fin m) (a : Triple m) :=
  if i = a.1 ∧ j = a.2.1 then A a.1 a.2.2 * B a.2.2 a.2.1 else 0

theorem check (A B : Mat m) (i j : Fin m) (xs : List (Triple m)) (d : Dest m t)
    (r : Fin t → ℝ) :
    (run A B (code xs d) r).val i j = Arithmetic.read A B r (d i j) + (xs.map (val A B i j)).sum ∧
    (run A B (code xs d) r).ops = 2*xs.length := by
  induction xs generalizing t with
  | nil => simp [run,code]
  | cons a xs ih =>
    let x := A a.1 a.2.2 * B a.2.2 a.2.1
    let y := x + Arithmetic.read A B r (d a.1 a.2.1)
    let u : Fin (t+2) → ℝ := Fin.cons y (Fin.cons x r)
    have h : Arithmetic.read A B u (put a d i j) = Arithmetic.read A B r (d i j) + val A B i j a := by
      unfold u put val
      split
      next he => rw [he.1,he.2]; simp [Arithmetic.read, y,x,add_comm]
      next => rw [read_move,read_move,add_zero]
    obtain ⟨h1,h2⟩ := ih (put a d) u
    rw [h] at h1
    rw [code,run]
    dsimp only
    rw [run]
    dsimp only
    rw [read_move]
    simp only [Arithmetic.read, operate, Fin.cons_zero, List.map_cons, List.sum_cons,
      List.length_cons]
    constructor
    · rw [← add_assoc]
      exact h1
    · change (run A B (code xs (put a d)) u).ops + 1 + 1 = _
      omega

def school (m : ℕ) : Program m 0 :=
  code (univ : Finset (Triple m)).toList (fun _ _ => .scalar 0)

def cubic : Multiplication 3 2 where
  program := school
  correct m _ A B := by
    ext i j
    unfold eval school
    rw [(check A B i j _ _ _).1]
    simp only [Arithmetic.read, zero_add]
    simp [Triple,Fintype.sum_prod_type,val,Matrix.mul_apply,ite_and]
  bound m hm A B := by
    let i : Fin m := ⟨0,hm⟩
    unfold eval school
    rw [(check A B i i _ _ _).2]
    simp [Triple]
    exact le_of_eq (by ring)

#print axioms cubic
end KE01.Arithmetic.Example
