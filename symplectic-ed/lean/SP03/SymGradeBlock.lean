module
public import SP03.SymGrade
public import SP03.SymBlockResult

/-! All stored block columns have the same character as their selected
commutations. This test uses the actual quadratic list and job codes. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail.Cubic
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000
set_option Elab.async false

def codeGrade (t : ℕ) :=
  let w := row Tables.cols (128+t/32)
  tagN (t%32) ^^^ (tagN (w/32%32) ^^^ tagN (w%32))

theorem code_grade (s : Slot 400) : codeGrade (code s) = slotGrade s := by
  have hs : s.1.val < 32 := s.1.isLt
  have ha : code s % 32 = s.1.val := by unfold code; omega
  have hb : code s / 32 = s.2.val := by unfold code; omega
  rw [codeGrade,ha,hb]
  rfl

def monoTest (blocks : ℕ → Block) (i : ℕ) :=
  let b := blocks i
  let x := jobGrade (row b.sources 0)
  all b.n fun j =>
    (jobGrade (row b.sources j) == x) && (codeGrade (row b.columns j) == x)

theorem monochrome0 : all 8 (monoTest Part0.blocks) = true := by decide +kernel
theorem monochrome1 : all 8 (monoTest Part1.blocks) = true := by decide +kernel

theorem zero_rhs {L : Lists} {blocks : ℕ → Block} (test : all 8 (monoTest blocks) = true)
    (h : Fin 8) (i : Fin (blocks h.val).n) (k : Missing L)
    (e : jobGrade (row (blocks h.val).sources i.val) ≠ slotGrade k.val) :
    ∑ j : Fin (blocks h.val).n,
      mat (blocks h.val).n (blocks h.val).coeff i j *
        delta L (row (blocks h.val).columns j.val) k = 0 := by
  have t := each test _ h.isLt
  apply Finset.sum_eq_zero
  intro j _
  have a := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (each t _ i.isLt)).1
  have b := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (each t _ j.isLt)).2
  have z : row (blocks h.val).columns j.val ≠ code k.val := by
    intro c
    rw [c,code_grade] at b
    exact e (a.trans b.symm)
  rw [delta,ite_eq_right z,mul_zero]

#print axioms zero_rhs
end Tail.Cubic
end SP03.SymBoundary
end
