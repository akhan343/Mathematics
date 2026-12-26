module
public import SP03.SymBoundaryProduct

/-! Small matrix certificates for the last two homogeneous steps. -/
@[expose] public section
namespace SP03.SymBoundary.Tail
open SymHidden Matrix
set_option maxHeartbeats 1000000

def wide (k : ℕ) (A : Array ℕ) : Matrix (Fin k) (Fin 38) F :=
  of fun i j => digit (row A i.val) j.val

def narrow (k : ℕ) (M : Array ℕ) : Matrix (Fin 38) (Fin k) F :=
  of fun i j => read (row M i.val) j.val

def test (k : ℕ) (M A : Array ℕ) (f : ℕ → ℕ → ℕ) :=
  all k (fun i => fits 38 (row A i)) &&
  all 38 fun i => all 38 fun j => digit (contract k (row M i) A) j % 1009 == f i j

theorem verified {k : ℕ} {M A : Array ℕ} {f : ℕ → ℕ → ℕ}
    (s : k < 256) (h : test k M A f = true) (i j : Fin 38) :
    (narrow k M * wide k A) i j = (f i.val j.val : F) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have e := rectangular s (row M i.val) A (each a) j.isLt
  have r := beq_iff_eq.mp (each (each b _ i.isLt) _ j.isLt)
  rw [← ZMod.natCast_mod,r] at e
  exact e.symm

structure Endgame (A B : Matrix (Fin 75) (Fin 38) F) : Prop where
  cert : ∃ (M : Matrix (Fin 38) (Fin 75) F) (N : Matrix (Fin 38) (Fin 38) F),
    M * A = N ∧ M * B = 1 ∧ N * N = 0

theorem certificate {A B M N T : Array ℕ}
    (ma : test 75 M A (fun i j => read (row N i) j) = true)
    (mb : test 75 M B (fun i j => if i=j then 1 else 0) = true)
    (nt : test 38 N T (fun _ _ => 0) = true)
    (eq : all 38 (fun i => all 38 fun j => digit (row T i) j == read (row N i) j) = true) :
    Endgame (wide 75 A) (wide 75 B) := by
  have e : wide 38 T = narrow 38 N := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun n : ℕ => (n:F)) (beq_iff_eq.mp (each (each eq _ i.isLt) _ j.isLt))
  refine ⟨narrow 75 M,narrow 38 N,?_,?_,?_⟩
  · exact Matrix.ext (verified (by decide) ma)
  · apply Matrix.ext
    intro i j
    rw [verified (by decide) mb,Matrix.one_apply]
    by_cases h : i=j <;> simp [Fin.val_inj,h]
  · have z : narrow 38 N * wide 38 T = 0 := by
      apply Matrix.ext
      intro i j
      rw [verified (by decide) nt,Nat.cast_zero,Matrix.zero_apply]
    rwa [e] at z

#print axioms certificate
end SP03.SymBoundary.Tail
end
