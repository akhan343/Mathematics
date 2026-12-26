module
public import SP03.SymCubicData
public import SP03.SymSparseCheck

/-! The finite tests for cubic coefficients. We check all coordinates
before forming the two sparse sums in a commutation. -/
@[expose] public section
namespace SP03.SymCubic
open SymHidden SymWord
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open SymBoundary SymBoundary.Tail SymBoundary.Tail.Cubic
open SymmetricCut.Place.TracePole.Macaulay.Steps

def shape (j : ℕ) : Bool :=
  (read pairs j == row Tables.cols (128+j)) && decide (0 < read pairs j/32%32)

theorem shapes : all 400 shape = true := by decide +kernel

theorem pair_ok (j : Fin 400) :
    read pairs j.val / 32 % 32 = (links j).1.val ∧
    read pairs j.val % 32 = (links j).2.val ∧ (links j).1 ≠ 0 := by
  have h := each shapes _ j.isLt
  simp only [shape,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have a : read pairs j.val / 32 % 32 = (links j).1.val := by rw [h.1]; rfl
  refine ⟨a,by rw [h.1]; rfl,?_⟩
  intro hz
  rw [hz] at a
  exact (Nat.ne_of_gt h.2) a

def value (s : Store) (p : Bool) (i j l : ℕ) :=
  combo 96 (SymSparse.code p j l) (s.get i)

def lookup (s : Store) (p : Bool) (i j : ℕ) : Bool :=
  let a := read pairs j / 32 % 32
  let b := read pairs j % 32
  let w := s.get i j
  if a < i then sameVec (value s p a i b) w
  else valid w && (w == unitVec (SymPosition.idx p i j))

def line (s : Store) (p : Bool) (i : ℕ) := all 400 (lookup s p i)

def compare (s : Store) (p : Bool) (t r : ℕ) : Bool :=
  let i := t%32
  let j := t/32%32
  let l := t/1024%32
  decide (i ≠ 0) && decide (j ≠ 0) &&
    difference (value s p i j l) (value s p j i l) r

def group (s : Store) (p : Bool) (blocks : ℕ → Block) (g : ℕ) : Bool :=
  let b := blocks g
  all b.n fun i => compare s p (row b.sources i) (row b.coeff i)

theorem combo_eq {z : ℕ → ℕ} (h : Good z) {n : ℕ} (hn : n ≤ 96) (w j : ℕ)
    (hj : j < 96) :
    (digit (combo n w z) j : F) =
    SymSparse.tsum n w (fun i => (digit (z i.val) j : F)) := by
  induction n generalizing w with
  | zero => simp [combo,SymSparse.tsum,digit]
  | succ n ih =>
    rw [combo,SymSparse.tsum]
    by_cases hw : w = 0
    · simp [hw,digit]
    rw [ite_eq_right hw,ite_eq_right hw,cast_add_mul
      (combo_le h (n:=n) (by omega) _) (head_le h w)
      (by have := step_le (n:=n) w; unfold base; omega) j hj,ih (by omega),add_comm]
    rfl

#print axioms combo_eq
end SP03.SymCubic
end
