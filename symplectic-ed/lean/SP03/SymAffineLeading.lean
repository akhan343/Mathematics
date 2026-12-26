module
public import SP03.SymAffineThreeTest

/-! Lift the checked leading pair coefficients to the affine critical
algebra. The correction is affine-linear, hence its products by a chart
letter belong to the preceding filtration piece. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber PrimeLift
open Matrix MvPolynomial
open _root_.SP03.SymmetricCut.Compressed.Pencil

def three (i : Fin 433) := word (Third.kept i.val)

namespace Third
open SymBoundary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev grid (r : Fin 64) : Fin 162 := ⟨r.val,by omega⟩
abbrev coeff (r : Fin 64) := entry Tables.G (grid r)
abbrev column := mon Tables.cols
abbrev relation (r : Fin 64) := ∑ j, coeff r j • column j

theorem as_quad (r : Fin 64) :
    relation r = quadratic (assemble Tables.basis) (Marked.pixel r).1 (Marked.pixel r).2 := by
  have h : evalQ (fun i j => (SymBoundary.term Tables.basis Tables.tr Tables.B
      Tables.C r.val i.val j.val : k)) = relation r := by
    rw [as_cols Tables.shape_ok]
    symm
    apply Finset.sum_congr rfl
    intro j _
    have eq := beq_iff_eq.mp (SymHidden.each (Bool.and_eq_true_iff.mp
      (Tables.equations r.val (Nat.zero_le _) (by omega))).2 _ j.isLt)
    have e : (SymBoundary.pair Tables.cols j).2.val = SymHidden.row Tables.cols j.val%32 := rfl
    rw [coeff,entry,show (grid r).val = r.val from rfl,eq,← (pair_spec Tables.shape_ok j).1,
      ← e,ZMod.natCast_mod,Nat.cast_add]
    simp only [polarize,apply_ite Nat.cast,Fin.val_inj,Nat.cast_zero,column]
  obtain ⟨l,m⟩ := num_pixel r
  rw [← h]
  simp only [SymBoundary.term,show r.val < 128 by omega,r.isLt,ite_true,
    Nat.mod_eq_of_lt r.isLt,← l,← m,quad_eval]

theorem read_chart : q.toRingHom.mapMatrix (assemble Tables.basis) =
    Residue.matrix (data sample) := by
  rw [← shrink_Y Tables.frames]
  ext i j
  exact Residue.read_shrink Marked.chart two (X (i,j))

open Marked.Tail in
theorem linear_tail (r : Fin 64) : q (relation r) ∈ F q 1 := by
  let Y := Residue.matrix (data sample)
  have y : inside L Y := by
    intro i j
    change Residue.matrix (data sample) i j ∈ L
    rw [← read_chart]
    simp only [assemble,Matrix.sum_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.smul_apply,smul_eq_mul,map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [mul_comm,← Algebra.smul_def]
    change q (SymBoundary.decode Tables.basis a i j • X a) ∈ L
    rw [map_smul]
    exact L.smul_mem _ (letter_in a)
  let H := (f.mapMatrix (data sample))ᵀ * Y * Marked.Tail.J
  have h : inside L H := by
    have v := (y.left (data sample)ᵀ).right Jk
    rw [jmap] at v
    exact v
  have t : quadratic Y = Marked.Tail.J - (H + Hᵀ) := by
    have e := Residue.point (data sample)
    change Yᵀ*Marked.Tail.J*Y-Marked.Tail.J+(((f.mapMatrix (data sample)-Y)ᵀ*Y*Marked.Tail.J)+
      ((f.mapMatrix (data sample)-Y)ᵀ*Y*Marked.Tail.J)ᵀ) = 0 at e
    rw [← sub_eq_zero,← e]
    simp only [quadratic,H,Marked.Tail.J,transpose_sub,Matrix.sub_mul]
    abel
  rw [as_quad]
  change q.toRingHom.mapMatrix (SymHidden.B (assemble Tables.basis) (assemble Tables.basis)) _ _ ∈ L
  rw [SymHidden.B_map,read_chart]
  change quadratic Y _ _ ∈ L
  rw [t]
  exact (jlow.sub (h.add h.tr)) _ _

def pref (c : Bool) (h : ℕ) : S := if c then X (letterNum h) else 1
def previous (c : Bool) := Residue.sector Marked.chart two (if c then 2 else 1)
def span433 := listSpan k (image ∘ three)

theorem sorted (c : Bool) (h : ℕ) (j : Fin 528) :
    word (raw c h j.val) = pref c h * column j := by
  have a : pairIdx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [raw,a,word,pref,column,mon]
  split_ifs <;> simp <;> ring

theorem rows (c : Bool) (h : ℕ) (r : Fin 64) :
    (∑ j, coeff r j • image (word (raw c h j.val))) ∈ previous c := by
  have e : q (pref c h * relation r) ∈ F q (if c then 2 else 1) := by
    cases c
    · simp only [pref,Bool.false_eq_true,ite_false,one_mul]
      exact linear_tail r
    rw [pref,ite_eq_left rfl,map_mul]
    exact F_times q (linear_tail r) _
  have b : image (pref c h * relation r) ∈ previous c := ⟨_,e,rfl⟩
  simpa only [sorted,relation,Finset.mul_sum,mul_smul_comm,map_sum,map_smul] using b

#print axioms rows
end Third
end SP03.SymAffine
end
