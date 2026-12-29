module

public import FR11.GeneralRigidity

/-!
# Hermitian anticommuting systems at the divisibility limit

Block recursion uses the three Pauli directions. Orthogonality of
different generators and trace zero follow from anticommutation.
-/

@[expose] public section

noncomputable section

open Matrix Complex

namespace FR11.Stability

open Pauli

variable {d n : ℕ}

structure Spin (G : Family ℂ d n) : Prop extends Involutions G where
  herm : ∀ i, (G i).IsHermitian
  traceless : ∀ i, trace (G i) = 0

namespace Spin

abbrev Block (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ

def Z (d : ℕ) : Block d := fromBlocks 1 0 0 (-1)
def X (d : ℕ) : Block d := fromBlocks 0 1 1 0
def Y (T : Mat d) : Block d := fromBlocks 0 (-(I • T)) (I • T) 0

theorem hermZ : (Z d).IsHermitian := by
  simp [IsHermitian, fromBlocks_conjTranspose, Z]

theorem hermX : (X d).IsHermitian := by
  simp [IsHermitian, fromBlocks_conjTranspose, X]

theorem hermY {T : Mat d} (h : T.IsHermitian) : (Y T).IsHermitian := by
  simp [IsHermitian, fromBlocks_conjTranspose, Y, h.eq]

theorem ZZ : Z d * Z d = 1 := by
  simp [Z, fromBlocks_multiply]

theorem XX : X d * X d = 1 := by
  simp [X, fromBlocks_multiply]

theorem ZX : Z d * X d = -(X d * Z d) := by
  simp [Z, X, fromBlocks_multiply, fromBlocks_neg]

theorem ZY (T : Mat d) : Z d * Y T = -(Y T * Z d) := by
  simp [Z, Y, fromBlocks_multiply, fromBlocks_neg]

theorem XY (T : Mat d) : X d * Y T = -(Y T * X d) := by
  simp [X, Y, fromBlocks_multiply, fromBlocks_neg]

theorem YY (T S : Mat d) : Y T * Y S = fromBlocks (T*S) 0 0 (T*S) := by
  simp [Y, fromBlocks_multiply, smul_smul]

def blocks (G : Family ℂ d n) : Fin (n+2) → Block d :=
  Fin.cons (α := fun _ => Block d) (Z d)
    (Fin.cons (α := fun _ => Block d) (X d) (Y ∘ G))

theorem blocks_hermitian {G : Family ℂ d n} (hg : ∀ i, (G i).IsHermitian)
    (i : Fin (n+2)) : (blocks G i).IsHermitian := by
  cases i using Fin.cases with
  | zero => exact hermZ
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hermX
    | succ i => exact hermY (hg i)

theorem blocks_sq {G : Family ℂ d n} (hg : Involutions G)
    (i : Fin (n+2)) : blocks G i * blocks G i = 1 := by
  cases i using Fin.cases with
  | zero => exact ZZ
  | succ i =>
    cases i using Fin.cases with
    | zero => exact XX
    | succ i => change Y (G i) * Y (G i) = _; rw [YY, hg.squares, fromBlocks_one]

theorem blocks_anti {G : Family ℂ d n} (hg : Involutions G)
    (i j : Fin (n+2)) (hij : i ≠ j) :
    blocks G i * blocks G j = -(blocks G j * blocks G i) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      cases j using Fin.cases with
      | zero => exact ZX
      | succ j => exact ZY (G j)
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact neg_eq_iff_eq_neg.mp ZX.symm
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => exact XY (G j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact neg_eq_iff_eq_neg.mp (ZY (G i)).symm
      | succ j =>
        cases j using Fin.cases with
        | zero => exact neg_eq_iff_eq_neg.mp (XY (G i)).symm
        | succ j =>
          change Y (G i) * Y (G j) = -(Y (G j) * Y (G i))
          rw [YY, YY, hg.anti i j (by simpa using hij), fromBlocks_neg, neg_zero]

theorem realize (k : ℕ) (hdiv : 2^k ∣ d) :
    ∃ G : Family ℂ d (2*k+1), Involutions G ∧ ∀ i, (G i).IsHermitian := by
  induction k generalizing d with
  | zero =>
    exact ⟨fun _ => 1, ⟨fun _ => one_mul _, fun i j h => (h (by omega)).elim⟩,
      fun _ => isHermitian_one⟩
  | succ k ih =>
    obtain ⟨r,rfl⟩ := hdiv
    rw [show 2^(k+1) * r = 2^k * r + 2^k * r by ring, show 2*(k+1)+1 = 2*k+1+2 by omega]
    obtain ⟨G,hg,hh⟩ := ih (d := 2^k*r) (dvd_mul_right _ _)
    let e : Fin (2^k*r) ⊕ Fin (2^k*r) ≃ Fin (2^k*r+2^k*r) := finSumFinEquiv
    let L := reindexAlgEquiv ℂ ℂ e
    refine ⟨fun i => L (blocks G i), ⟨?_, ?_⟩, fun i => (blocks_hermitian hh i).reindex e⟩
    · intro i
      rw [← map_mul, blocks_sq hg, map_one]
    · intro i j hij
      rw [← map_mul, ← map_mul, blocks_anti hg i j hij, map_neg]

def size (d : ℕ) := if 2 ∣ d then 2 * d.factorization 2 + 1 else 0

theorem exists_max (hd : 0 < d) : ∃ G : Family ℂ d (size d), Spin G := by
  by_cases he : 2 ∣ d
  · rw [size, ite_eq_left he]
    have hk : 1 ≤ d.factorization 2 := by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp
      simpa using he
    obtain ⟨G,hg,hh⟩ := realize (d.factorization 2) (Nat.ordProj_dvd d 2)
    refine ⟨G, hg, hh, fun i => ?_⟩
    by_cases hi : i = 0
    · subst i
      exact anti_trace (hg.squares ⟨1,by omega⟩)
        (hg.anti _ _ (fun h => by have := congrArg Fin.val h; simp at this))
    · exact anti_trace (hg.squares 0) (hg.anti _ _ (Ne.symm hi))
  · rw [size, ite_eq_right he]
    exact ⟨Fin.elim0, ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

end Spin
end FR11.Stability
