module
public import SP03.SymPositionCheck

/-! Each missing cubic slot has an unambiguous coordinate in its own
character. Coefficient tests on that character may thus compare the
single packed digit at the reverse index. -/
@[expose] public section
noncomputable section
namespace SP03.SymPosition
open SymHidden SymBoundary SymBoundary.Tail SymBoundary.Tail.Cubic
open SymmetricCut.Place.TracePole.Macaulay.Steps
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Lookup
variable {L : Lists} {p : Bool} {blocks : ℕ → Block}
    (h : Lookup L p blocks)
include h

theorem label_inj {a b : Fin 8} (e : label blocks a.val = label blocks b.val) : a = b := by
  have t := each (each h.unique _ a.isLt) _ b.isLt
  simp only [e,bne_self_eq_false,Bool.false_or,beq_iff_eq] at t
  exact Fin.ext t

theorem source (g : Fin 8) (i : Fin (blocks g.val).n) :
    jobGrade (row (blocks g.val).sources i.val) = label blocks g.val :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (each (each h.grades _ g.isLt) _ i.isLt)).1

theorem inverse (g : Fin 8) (i : Fin (blocks g.val).n) :
    decode p (row (blocks g.val).columns i.val) = i.val :=
  beq_iff_eq.mp (each (Bool.and_eq_true_iff.mp (each h.index _ g.isLt)).2 _ i.isLt)

theorem locate (k : Missing L) :
    ∃ g : Fin 8, ∃ j : Fin (blocks g.val).n, label blocks g.val = slotGrade k.val ∧
      row (blocks g.val).columns j.val = code k.val ∧ position p k = j.val := by
  obtain ⟨g,j,e⟩ := h.find k
  have gr := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (each (each h.grades _ g.isLt) _ j.isLt)).2
  rw [e,code_grade] at gr
  have a := h.inverse g j
  rw [e,decode_slot] at a
  exact ⟨g,j,gr.symm,e,a⟩

theorem bound (k : Missing L) : position p k < 96 := by
  obtain ⟨g,j,_,_,eq⟩ := h.locate k
  rw [eq]
  exact j.isLt.trans_le (of_decide_eq_true (Bool.and_eq_true_iff.mp (each h.index _ g.isLt)).1)

theorem same_position {k l : Missing L} (same : slotGrade k.val = slotGrade l.val)
    (atpos : position p k = position p l) : k.val = l.val := by
  obtain ⟨a,i,ha,ea,u⟩ := h.locate k
  obtain ⟨b,j,hb,eb,v⟩ := h.locate l
  have ab : a = b := h.label_inj (ha.trans (same.trans hb.symm))
  subst b
  have ij : i = j := Fin.ext (u.symm.trans (atpos.trans v))
  subst j
  exact Cubic.injective (ea.symm.trans eb)

theorem canonical (i : Letter) (j : Fin 400) (nz : i ≠ 0) (e : i ≤ (links j).1)
    (k : Missing L) (same : Cubic.tag i ^^^ grade j = slotGrade k.val) :
    (if k.val = (i,j) then (1:F) else 0) =
      (if idx p i.val j.val = position p k then 1 else 0) := by
  have iff : k.val = (i,j) ↔ idx p i.val j.val = position p k := by
    constructor
    · intro v
      rw [position,v]
    intro v
    have le : order i ≤ order (links j).1 := by
      rw [order,ite_eq_right nz,order]
      split
      · exact (show i.val < 32 from i.isLt).le
      · exact e
    by_cases mem : (i,j) ∈ Set.range L.a3
    · obtain ⟨t,eq⟩ := mem
      have a := h.absent t
      rw [eq] at a
      have b : idx p i.val j.val < 96 := v.symm ▸ h.bound k
      exact (show ¬127 < 96 by decide) (a ▸ b) |>.elim
    let l : Missing L := ⟨(i,j),le,mem⟩
    exact (h.same_position (k:=l) (l:=k) same v).symm
  simp only [iff]

theorem rhs (g : Fin 8) (i : Fin (blocks g.val).n) (k : Missing L)
    (same : jobGrade (row (blocks g.val).sources i.val) = slotGrade k.val) :
    (∑ j : Fin (blocks g.val).n, mat (blocks g.val).n (blocks g.val).coeff i j *
      delta L (row (blocks g.val).columns j.val) k) =
      (SymHidden.read (row (blocks g.val).coeff i.val) (position p k) : F) := by
  obtain ⟨a,j,ha,ea,jp⟩ := h.locate k
  have ag : a = g := h.label_inj (ha.trans (same.symm.trans (h.source g i)))
  subst a
  rw [Finset.sum_eq_single j]
  · rw [delta,ite_eq_left ea,mul_one,jp]
    rfl
  · intro l _ ne
    have d : row (blocks g.val).columns l.val ≠ code k.val := by
      intro eq
      have b := h.inverse g l
      rw [eq,decode_slot] at b
      exact ne (Fin.ext (b.symm.trans jp))
    rw [delta,ite_eq_right d,mul_zero]
  simp

end Lookup

theorem bound0 (k : Missing ordinary) : position false k < 96 := lookup0.bound k
theorem bound1 (k : Missing mixed) : position true k < 96 := lookup1.bound k

theorem canonical0 (i : Letter) (j : Fin 400) (nz : i ≠ 0) (e : i ≤ (links j).1)
    (k : Missing ordinary) (same : Cubic.tag i ^^^ grade j = slotGrade k.val) :
    (if k.val = (i,j) then (1:F) else 0) =
      (if idx false i.val j.val = position false k then 1 else 0) :=
  lookup0.canonical i j nz e k same

theorem canonical1 (i : Letter) (j : Fin 400) (nz : i ≠ 0) (e : i ≤ (links j).1)
    (k : Missing mixed) (same : Cubic.tag i ^^^ grade j = slotGrade k.val) :
    (if k.val = (i,j) then (1:F) else 0) =
      (if idx true i.val j.val = position true k then 1 else 0) :=
  lookup1.canonical i j nz e k same

theorem rhs0 (g : Fin 8) (i : Fin (Part0.blocks g.val).n) (k : Missing ordinary)
    (same : jobGrade (row (Part0.blocks g.val).sources i.val) = slotGrade k.val) :
    (∑ j : Fin (Part0.blocks g.val).n,
      mat (Part0.blocks g.val).n (Part0.blocks g.val).coeff i j *
        delta ordinary (row (Part0.blocks g.val).columns j.val) k) =
      (SymHidden.read (row (Part0.blocks g.val).coeff i.val) (position false k) : F) :=
  lookup0.rhs g i k same

theorem rhs1 (g : Fin 8) (i : Fin (Part1.blocks g.val).n) (k : Missing mixed)
    (same : jobGrade (row (Part1.blocks g.val).sources i.val) = slotGrade k.val) :
    (∑ j : Fin (Part1.blocks g.val).n,
      mat (Part1.blocks g.val).n (Part1.blocks g.val).coeff i j *
        delta mixed (row (Part1.blocks g.val).columns j.val) k) =
      (SymHidden.read (row (Part1.blocks g.val).coeff i.val) (position true k) : F) :=
  lookup1.rhs g i k same

#print axioms bound0
#print axioms bound1
#print axioms canonical0
#print axioms canonical1
#print axioms rhs0
#print axioms rhs1
end SP03.SymPosition
end
