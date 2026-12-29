module

public import RA17.Box
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Periodic orthogonal designs for real recovery

This file builds the classical Hurwitz–Radon lower bound on kernel dimension,
using the four small real designs and a block construction adding eight parameters
per factor of sixteen. It gives upper bounds on measurements. It does not rely on
the topological upper bound on the dimension of a nonsingular space.
-/

@[expose] public section
noncomputable section
namespace RA17.Clifford
open Matrix Module
open scoped Kronecker

variable {k l d e r c : ℕ}

/-- Every column is orthogonal to the others and has squared norm equal to
the sum of squares of the parameters. -/
structure Design (k d : ℕ) where
  pencil : (Fin k → ℝ) →ₗ[ℝ] Mat d
  gram (x : Fin k → ℝ) : (pencil x)ᵀ * pencil x = (∑ i, x i ^ 2) • (1 : Mat d)

namespace Design
variable (A : Design k d)

theorem gram_rev (x : Fin k → ℝ) : A.pencil x * (A.pencil x)ᵀ =
    (∑ i, x i ^ 2) • (1 : Mat d) := by
  by_cases hx : x = 0
  · simp [hx]
  let q := ∑ i, x i ^ 2
  have hq : q ≠ 0 := (sumSquares_pos _ hx).ne'
  have ha : (q⁻¹ • (A.pencil x)ᵀ) * A.pencil x = 1 := by
    rw [Matrix.smul_mul, A.gram x, inv_smul_smul₀ hq]
  rw [mul_eq_one_comm, Matrix.mul_smul] at ha
  exact (inv_smul_eq_iff₀ hq).mp ha

theorem rank (x : Fin k → ℝ) (hx : x ≠ 0) : (A.pencil x).rank = d := by
  have h := Matrix.rank_mul_le_right (A.pencil x)ᵀ (A.pencil x)
  rw [A.gram, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (sumSquares_pos _ hx).ne'), Matrix.rank_one,
    Fintype.card_fin] at h
  exact le_antisymm (A.pencil x).rank_le_width h

theorem injective (hd : 0 < d) : Function.Injective A.pencil := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have hr := A.rank x h
  rw [hx, Matrix.rank_zero] at hr
  exact hd.ne hr

theorem highRank (hd : 0 < d) (hc : 1 ≤ c) : HighRank c A.pencil.range := by
  rintro _ ⟨x,rfl⟩ hn
  have hx : x ≠ 0 := by rintro rfl; exact hn (map_zero _)
  rw [A.rank x hx]
  omega

include A in
theorem le_M (hd : 0 < d) (hc : 1 ≤ c) : k ≤ M d c := by
  simpa only [LinearMap.finrank_range_of_inj (A.injective hd), finrank_pi, Fintype.card_fin]
    using dim_le_M (A.highRank hd hc)

include A in
theorem mu_le_sub (hr : 2*r < d) : mu d r ≤ d^2-k := by
  rw [mu_eq_sq_sub_M hr]
  exact Nat.sub_le_sub_left (A.le_M (by omega) (by omega)) _

private theorem reindex_gram {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι ≃ Fin d) (B : Matrix ι ι ℝ) (t : ℝ) (h : Bᵀ * B = t • 1) :
    (reindexAlgEquiv ℝ ℝ f B)ᵀ * reindexAlgEquiv ℝ ℝ f B = t • 1 := by
  have ht : (reindexAlgEquiv ℝ ℝ f B)ᵀ = reindexAlgEquiv ℝ ℝ f Bᵀ :=
    Matrix.transpose_reindex _ _ _
  rw [ht, ← map_mul, h, map_smul, map_one]

/-- Repeat the same block along a diagonal, up to a fixed index permutation. -/
def inflate (s : ℕ) : Design k (d*s) where
  pencil := {
    toFun := fun x => reindexAlgEquiv ℝ ℝ finProdFinEquiv
      (A.pencil x ⊗ₖ (1 : Mat s))
    map_add' := by intro x y; rw [map_add, Matrix.add_kronecker, map_add]
    map_smul' := by intro t x; rw [map_smul, Matrix.smul_kronecker, map_smul]; rfl
  }
  gram x := by
    apply reindex_gram
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, A.gram,
      Matrix.transpose_one, Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]

/-- Two independent pencils act on separate tensor factors. -/
def block (P : Mat d) (Q : Mat e) :=
  Matrix.fromBlocks (P ⊗ₖ (1 : Mat e)) ((1 : Mat d) ⊗ₖ Q)
    (-((1 : Mat d) ⊗ₖ Qᵀ)) (Pᵀ ⊗ₖ (1 : Mat e))

theorem block_gram (B : Design l e) (x : Fin k → ℝ) (y : Fin l → ℝ) :
    (block (A.pencil x) (B.pencil y))ᵀ * block (A.pencil x) (B.pencil y) =
      ((∑ i, x i ^ 2) + (∑ j, y j ^ 2)) • 1 := by
  simp only [block, Matrix.fromBlocks_transpose, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_neg, Matrix.transpose_one, Matrix.transpose_transpose,
    Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, A.gram, A.gram_rev,
    B.gram, B.gram_rev, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, add_neg_cancel]
  rw [add_comm ((∑ j, y j ^ 2) • _), ← add_smul]
  conv_rhs => rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]


def flat (d e : ℕ) :
    ((Fin d × Fin e) ⊕ (Fin d × Fin e)) ≃ Fin (d*e+d*e) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- Two orthogonal designs give one in the sum of the parameter dimensions,
with matrix size twice the product of the two input sizes. -/
def join (B : Design l e) : Design (k+l) (d*e+d*e) where
  pencil := {
    toFun := fun x => reindexAlgEquiv ℝ ℝ (flat d e)
      (block (A.pencil (x ∘ Fin.castAdd l)) (B.pencil (x ∘ Fin.natAdd k)))
    map_add' := by
      intro x y
      change reindexAlgEquiv ℝ ℝ _
        (block (A.pencil ((x ∘ Fin.castAdd l) + (y ∘ Fin.castAdd l)))
          (B.pencil ((x ∘ Fin.natAdd k) + (y ∘ Fin.natAdd k)))) = _
      simp only [map_add, block, Matrix.transpose_add, Matrix.add_kronecker,
        Matrix.kronecker_add, neg_add, ← Matrix.fromBlocks_add]
    map_smul' := by
      intro t x
      change reindexAlgEquiv ℝ ℝ _
        (block (A.pencil (t • (x ∘ Fin.castAdd l))) (B.pencil (t • (x ∘ Fin.natAdd k)))) = _
      simp only [map_smul, block, Matrix.transpose_smul, Matrix.smul_kronecker,
        Matrix.kronecker_smul, ← smul_neg, ← Matrix.fromBlocks_smul, RingHom.id_apply]
  }
  gram x := by
    apply reindex_gram
    rw [Fin.sum_univ_add]
    exact A.block_gram B _ _

theorem det_sq (x : Fin k → ℝ) :
    (A.pencil x).det ^ 2 = (∑ i, x i ^ 2) ^ d := by
  have h := congrArg Matrix.det (A.gram x)
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, sq] using h

end Design

/-- The scalar seed. -/
def realSeed : Design 1 1 where
  pencil := {
    toFun := fun x => x 0 • (1 : Mat 1)
    map_add' := by intro x y; rw [Pi.add_apply, add_smul]
    map_smul' := by intro t x; rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rfl
  }
  gram x := by
    simp [Matrix.transpose_smul, smul_smul, sq]

/-- The complex seed. -/
def complexSeed : Design 2 2 := realSeed.join realSeed


def evaluate (T : Matrix (Fin d) (Fin d) ((Fin k → ℝ) →ₗ[ℝ] ℝ)) :
    (Fin k → ℝ) →ₗ[ℝ] Mat d where
  toFun x := Matrix.of fun i j => T i j x
  map_add' x y := by ext i j; exact map_add (T i j) _ _
  map_smul' t x := by ext i j; exact map_smul (T i j) _ _

def quaternionTable : Matrix (Fin 4) (Fin 4) ((Fin 4 → ℝ) →ₗ[ℝ] ℝ) :=
  let X : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  !![ X 0, -X 1, -X 2, -X 3;
      X 1,  X 0, -X 3,  X 2;
      X 2,  X 3,  X 0, -X 1;
      X 3, -X 2,  X 1,  X 0]

set_option maxHeartbeats 8000000 in
def quaternionSeed : Design 4 4 where
  pencil := evaluate quaternionTable
  gram x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, evaluate, quaternionTable, Fin.sum_univ_succ] <;> ring


def octonionTable : Matrix (Fin 8) (Fin 8) ((Fin 8 → ℝ) →ₗ[ℝ] ℝ) :=
  let X : Fin 8 → (Fin 8 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  !![ X 0, -X 1, -X 2, -X 3, -X 4, -X 5, -X 6, -X 7;
      X 1,  X 0, -X 3,  X 2, -X 5,  X 4,  X 7, -X 6;
      X 2,  X 3,  X 0, -X 1, -X 6, -X 7,  X 4,  X 5;
      X 3, -X 2,  X 1,  X 0, -X 7,  X 6, -X 5,  X 4;
      X 4,  X 5,  X 6,  X 7,  X 0, -X 1, -X 2, -X 3;
      X 5, -X 4,  X 7, -X 6,  X 1,  X 0,  X 3, -X 2;
      X 6, -X 7, -X 4,  X 5,  X 2, -X 3,  X 0,  X 1;
      X 7,  X 6, -X 5, -X 4,  X 3,  X 2, -X 1,  X 0]

set_option maxHeartbeats 8000000 in
def octonionSeed : Design 8 8 where
  pencil := evaluate octonionTable
  gram x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, evaluate, octonionTable, Fin.sum_univ_succ] <;> ring

theorem octonion_gram (x : Fin 8 → ℝ) :
    (evaluate octonionTable x)ᵀ * evaluate octonionTable x =
    (∑ i, x i ^ 2) • (1 : Mat 8) := octonionSeed.gram x

#print axioms Design.gram_rev
#print axioms Design.rank
#print axioms Design.le_M
#print axioms Design.mu_le_sub
#print axioms Design.block_gram
#print axioms Design.inflate
#print axioms Design.join
#print axioms Design.det_sq
#print axioms quaternionSeed
#print axioms octonion_gram

end RA17.Clifford
