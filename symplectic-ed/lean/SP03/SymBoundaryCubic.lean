module
public import SP03.SymBoundaryJobs

/-! A single square minor indexed by omitted canonical triples suffices
for the cubic row inclusions. Its entries depend only on the verified
quadratic table, the retained words and the specified commutations. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail.Cubic
open scoped Classical
variable (L : Lists) (p : Bool)

abbrev Missing := {s : Slot 400 // order s.1 ≤ order (links s.2).1 ∧ s ∉ Set.range L.a3}
abbrev Target := space p 3 L.v3
def values (k : Missing L) : R := X k.val.1 * survivors k.val.2

def coords (i : Letter) (j : Fin 400) : Missing L → F :=
  if _h : order (links j).1 < order i then
    ∑ l, firstTable p i (links j).2 l • coords (links j).1 l
  else fun k => if k.val = (i,j) then 1 else 0
termination_by order i

def expansion (i j l : Letter) : Missing L → F :=
  ∑ k, firstTable p j l k • coords L p i k

theorem expand (i j l : Letter) (h : ∀ k, X i * survivors k -
      ∑ r, coords L p i k r • values L r ∈ Target L p) :
    X i * (X j * letters l) - ∑ r, expansion L p i j l r • values L r ∈ Target L p := by
  have t : X i * (X j * letters l - ∑ k, firstTable p j l k • survivors k) ∈ Target L p :=
    Submodule.mem_sup_right (Steps.times (first p j l) i)
  have v : (∑ k, firstTable p j l k • (X i * survivors k -
        ∑ r, coords L p i k r • values L r)) ∈ Target L p :=
    (Target L p).sum_mem fun k _ => (Target L p).smul_mem _ (h k)
  simp only [mul_sub,Finset.mul_sum,mul_smul_comm] at t
  simp only [smul_sub,Finset.smul_sum,smul_smul,Finset.sum_sub_distrib] at v
  rw [Finset.sum_comm (f:=fun k r => (firstTable p j l k * coords L p i k r) • values L r)] at v
  have e := (Target L p).add_mem t v
  rw [sub_add_sub_cancel] at e
  simpa only [expansion,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul] using e

theorem coeffs (i : Letter) (j : Fin 400) :
    X i * survivors j - ∑ r, coords L p i j r • values L r ∈ Target L p := by
  induction i using WellFounded.induction (measure order).wf generalizing j with
  | h i ih =>
    rw [coords]
    split
    · rename_i h
      have a := expand L p (links j).1 i (links j).2 (ih (links j).1 h)
      rw [mul_left_comm] at a
      exact a
    · rename_i h
      by_cases e : (i,j) ∈ Set.range L.a3
      · have ne (r : Missing L) : r.val ≠ (i,j) := fun b => r.property.2 (b.symm ▸ e)
        simp only [ne,ite_false,zero_smul,Finset.sum_const_zero,sub_zero]
        obtain ⟨k,hk⟩ := e
        apply Submodule.mem_sup_left
        apply Submodule.subset_span
        refine ⟨k,?_⟩
        change X (L.a3 k).1 * survivors (L.a3 k).2 = _
        rw [hk]
      · let r : Missing L := ⟨(i,j),le_of_not_gt h,e⟩
        have a (k : Missing L) : k.val = (i,j) ↔ k = r := ⟨fun z => Subtype.ext z,fun z => by rw [z]⟩
        simp only [a,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        change X i * survivors j - X i * survivors j ∈ _
        rw [sub_self]
        exact Submodule.zero_mem _

def job (data : Array ℕ) (k : Missing L) : Letter × Letter × Letter :=
  let x := row data k.val.1.val >>> (15*k.val.2.val)
  (⟨x%32,Nat.mod_lt _ (by decide)⟩,⟨(x/32)%32,Nat.mod_lt _ (by decide)⟩,
    ⟨(x/1024)%32,Nat.mod_lt _ (by decide)⟩)

def minor (data : Array ℕ) : Matrix (Missing L) (Missing L) F :=
  Matrix.of fun k =>
    let (i,j,l) := job L data k
    expansion L p i j l - expansion L p j i l

theorem rows (data : Array ℕ) (k : Missing L) :
    (∑ r, minor L p data k r • values L r) ∈ Target L p := by
  obtain ⟨i,j,l,e⟩ : ∃ i j l, job L data k = (i,j,l) := ⟨_,_,_,rfl⟩
  have h := (Target L p).sub_mem (expand L p j i l (coeffs L p j)) (expand L p i j l (coeffs L p i))
  rw [mul_left_comm (X j : R) (X i),sub_sub_sub_cancel_left] at h
  simpa only [minor,Matrix.of_apply,e,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib] using h

theorem third (data : Array ℕ) (h : (minor L p data).det ≠ 0) :
    Edge p 2 letters links L.a3 := by
  intro i j he ne
  let k : Missing L := ⟨(i,j),he,ne⟩
  let A := minor L p data
  have a : ∑ s, A⁻¹ k s • (∑ r, A s r • values L r) ∈ Target L p :=
    (Target L p).sum_mem fun s _ => (Target L p).smul_mem _ (rows L p data s)
  simp only [Finset.smul_sum,smul_smul] at a
  rw [Finset.sum_comm] at a
  simp only [← Finset.sum_smul,← Matrix.mul_apply,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)] at a
  have b : values L k ∈ Target L p := by simpa [Matrix.one_apply,ite_smul] using a
  exact b

/-- An explicit scalar determinant replaces the entire degree-three edge. -/
def Nonsingular (data : Array ℕ) := (minor L p data).det ≠ 0

structure Certificate (data : Array ℕ) : Prop where
  cubic : Nonsingular L p data
  later : L.Later p

theorem checks {data : Array ℕ} (h : Certificate L p data) : L.Checks p :=
  ⟨h.later, third L p data h.cubic⟩

#print axioms third
#print axioms checks
end Tail.Cubic
end SP03.SymBoundary
end
