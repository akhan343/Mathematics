module
public import SP03.SymFlag
public import SP03.SymGradeTable

/-! Projection of the verified quadratic pivots to the coordinates
strictly above the cutoff. Each of the eight characters uses at most
18 pivot rows. The coefficient matrix is stored by columns. -/
@[expose] public section
noncomputable section
namespace SP03.SymFourth
open MvPolynomial SymHidden SymBoundary SymBoundary.Tail SymBoundary.Tail.Cubic
open SymmetricCut.Compressed SymmetricCut.Place.TracePole SymFlag
open Macaulay Macaulay.Steps
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

abbrev Group := Fin 8
abbrev Root := Fin 18
abbrev Col := Fin 528

def firstAt (t : ℕ) := row Tables.cols t / 32 % 32
def groupAt (t : ℕ) :=
  let g := GradeTable.code t
  g / 8 * 2 + g / 2 % 2

def remData (p : Bool) := if p then Tables.rem1 else Tables.rem0

def rawCoeff (p : Bool) (r t : ℕ) :=
  if t < 128 then (if r = t then 1 else 0)
  else SymHidden.read (row (remData p) r) (t-128)

def atom (t : Col) := SymBoundary.mon Tables.cols t

theorem pivot_eq (p : Bool) (r : Fin 128) :
    (∑ t : Col, (rawCoeff p r.val t.val : F) • atom t) =
      atom (Fin.castAdd 400 r) + ∑ k, rest (remData p) r k • survivors k := by
  rw [Fin.sum_univ_add (a:=128) (b:=400)]
  have l (t : Fin 128) : (rawCoeff p r.val (Fin.castAdd 400 t).val : F) =
      if r = t then 1 else 0 := by
    simp [rawCoeff,t.isLt,Fin.val_inj]
  have u (k : Fin 400) : (rawCoeff p r.val (Fin.natAdd 128 k).val : F) =
      rest (remData p) r k := by
    rw [rawCoeff,Fin.val_natAdd,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    rfl
  simp only [l,u,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem pivot_mem (p : Bool) (r : Fin 128) :
    (∑ t : Col, (rawCoeff p r.val t.val : F) • atom t) ∈ rel p 2 := by
  rw [pivot_eq]
  cases p
  · exact SymBoundary.pivot (p:=false) Tables.frames Tables.shape_ok Tables.equations Tables.elim0 r
  · exact SymBoundary.pivot (p:=true) Tables.frames Tables.shape_ok Tables.equations Tables.elim1 r

theorem graded {p : Bool} {r : Fin 128} {t : Col}
    (h : (rawCoeff p r.val t.val : F) ≠ 0) : groupAt r.val = groupAt t.val := by
  have c : GradeTable.code r.val = GradeTable.code t.val := by
    rw [rawCoeff] at h
    split at h
    · split at h
      · rename_i e; rw [e]
      simp at h
    · rename_i e
      let k : Fin 400 := ⟨t.val-128,by omega⟩
      have ok : all 128 (GradeTable.fitsMask (remData p)) = true := by
        cases p
        · exact GradeTable.fits0
        · exact GradeTable.fits1
      have b := GradeTable.supports ok r k h
      rwa [show 128+k.val = t.val by dsimp [k]; omega] at b
  unfold groupAt
  rw [c]

theorem first_nonzero {t : Col} (ht : 32 ≤ t.val) : 0 < firstAt t.val := by
  have cert : all 528 (fun j => decide (j < 32 ∨ 0 < firstAt j)) = true := by
    decide +kernel
  exact (of_decide_eq_true (each cert _ t.isLt)).resolve_left (by omega)

theorem inactive {p : Bool} {r : Fin 128} {t : Col} {m : ℕ}
    (hr : 32 ≤ r.val) (ht : firstAt t.val ≤ m) :
    (rawCoeff p r.val t.val : F) • atom t ∈ cut p 2 m := by
  by_cases h : t.val < 32
  · rw [rawCoeff,ite_eq_left (show t.val < 128 by omega),ite_eq_right (show r.val ≠ t.val by omega),
      Nat.cast_zero,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.mem_sup_right
  change X (SymBoundary.pair Tables.cols t).1 * X (SymBoundary.pair Tables.cols t).2 ∈ axes m
  apply Ideal.mul_mem_right
  exact Ideal.subset_span ⟨(SymBoundary.pair Tables.cols t).1,first_nonzero (t:=t) (by omega),ht,rfl⟩

/-- The pairs and pivots are arranged by character. Each column holds
the 18 ten-bit coefficients at the indicated quadratic monomial. -/
structure Basis where
  widths : ℕ
  pairs : Array ℕ
  reverse : ℕ
  pivots : Array ℕ
  cs : Array (Array ℕ)

namespace Basis
def width (b : Basis) (g : ℕ) := SymHidden.read b.widths g
def pairId (b : Basis) (g k : ℕ) := SymHidden.read (row b.pairs g) k % 528
def rootId (b : Basis) (g r : ℕ) := SymHidden.read (row b.pivots g) r % 128
def coeff (b : Basis) (g k : ℕ) := row (b.cs[g]?.getD #[]) k
def col (b : Basis) (g k : ℕ) : Col := ⟨b.pairId g k,Nat.mod_lt _ (by decide)⟩
def root (b : Basis) (g r : ℕ) : Fin 128 := ⟨b.rootId g r,Nat.mod_lt _ (by decide)⟩
def term (b : Basis) (g k : ℕ) := atom (b.col g k)
def eqn (b : Basis) (g : Group) (r : Root) : R :=
  ∑ k : Fin (b.width g.val),
    (SymHidden.read (b.coeff g.val k.val) r.val : F) • b.term g.val k.val

def entryTest (b : Basis) (p : Bool) (m g k : ℕ) :=
  let t := b.pairId g k
  (decide (m < firstAt t) && (groupAt t == g) && (SymHidden.read b.reverse t == k)) &&
    all 18 fun r =>
      SymHidden.read (b.coeff g k) r == rawCoeff p (b.rootId g r) t

def groupTest (b : Basis) (p : Bool) (m g : ℕ) :=
  (all 18 fun r => decide (32 ≤ b.rootId g r) && (groupAt (b.rootId g r) == g)) &&
    all (b.width g) (b.entryTest p m g)

def linkTest (b : Basis) (m t : ℕ) :=
  if m < firstAt t then
    let g := groupAt t
    let k := SymHidden.read b.reverse t
    decide (k < b.width g) && (b.pairId g k == t)
  else true

def check (b : Basis) (p : Bool) (m : ℕ) :=
  all 8 (b.groupTest p m) && all 528 (b.linkTest m)

def Sound (b : Basis) (p : Bool) (m : ℕ) :=
  ∀ g r, b.eqn g r ∈ cut p 2 m

variable {b : Basis} {p : Bool} {m : ℕ}

private theorem sum_eq (ok : b.check p m = true) (g : Group) (r : Root) :
    b.eqn g r =
      ∑ t : Col with m < firstAt t.val ∧ groupAt t.val = g.val,
        (rawCoeff p (b.rootId g.val r.val) t.val : F) • atom t := by
  obtain ⟨cols,links⟩ := Bool.and_eq_true_iff.mp ok
  have h := (Bool.and_eq_true_iff.mp (each cols _ g.isLt)).2
  have e (k : Fin (b.width g.val)) :
      (m < firstAt (b.col g.val k.val).val ∧ groupAt (b.col g.val k.val).val = g.val ∧
        SymHidden.read b.reverse (b.col g.val k.val).val = k.val) ∧
      SymHidden.read (b.coeff g.val k.val) r.val =
        rawCoeff p (b.rootId g.val r.val) (b.col g.val k.val).val := by
    have a := Bool.and_eq_true_iff.mp (each h _ k.isLt)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    exact ⟨⟨a.1.1.1,a.1.1.2,a.1.2⟩,beq_iff_eq.mp (each a.2 _ r.isLt)⟩
  apply Finset.sum_bij (fun k _ => b.col g.val k.val)
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(e k).1.1,(e k).1.2.1⟩
  · intro k _ l _ eq
    exact Fin.ext ((e k).1.2.2.symm.trans
      ((congrArg (fun i : Col => SymHidden.read b.reverse i.val) eq).trans (e l).1.2.2))
  · intro t ht
    obtain ⟨a,c⟩ := (Finset.mem_filter.mp ht).2
    have v := each links _ t.isLt
    simp only [linkTest,ite_eq_left a,c,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    exact ⟨⟨_,v.1⟩,Finset.mem_univ _,Fin.ext v.2⟩
  intro k _
  rw [(e k).2]
  rfl

theorem sound (ok : b.check p m = true) : b.Sound p m := by
  intro g r
  have h := each (Bool.and_eq_true_iff.mp (each (Bool.and_eq_true_iff.mp ok).1 _ g.isLt)).1
    r.val r.isLt
  obtain ⟨hr,eg⟩ := Bool.and_eq_true_iff.mp h
  let a := b.root g.val r.val
  have pos : 32 ≤ a.val := of_decide_eq_true hr
  have gr : groupAt a.val = g.val := beq_iff_eq.mp eg
  have v : (∑ t : Col, (rawCoeff p a.val t.val : F) • atom t) ∈ cut p 2 m :=
    Submodule.mem_sup_left (pivot_mem p a)
  let P := fun t : Col => m < firstAt t.val ∧ groupAt t.val = g.val
  rw [← Finset.sum_filter_add_sum_filter_not _ P] at v
  rw [sum_eq ok]
  apply ((cut p 2 m).add_mem_iff_left (y:=∑ t : Col with ¬P t,
    (rawCoeff p a.val t.val : F) • atom t) ?_).mp v
  apply Submodule.sum_mem
  intro t ht
  by_cases le : firstAt t.val ≤ m
  · exact inactive pos le
  have ne : groupAt t.val ≠ g.val := fun z =>
    (Finset.mem_filter.mp ht).2 ⟨lt_of_not_ge le,z⟩
  have c : (rawCoeff p a.val t.val : F) = 0 := by
    by_contra nz
    exact ne ((graded (r:=a) (t:=t) nz).symm.trans gr)
  rw [c,zero_smul]
  exact Submodule.zero_mem _

end Basis
#print axioms Basis.sound
end SP03.SymFourth
end
