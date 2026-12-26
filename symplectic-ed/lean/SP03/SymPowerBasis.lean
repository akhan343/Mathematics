module
public import SP03.SymPowerFormat
public import SP03.SymPowerWord

/-! The 128 homogeneous pivots are grouped by character. Every quadratic
monomial of a given character occurs exactly once in its list. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open SymBoundary
abbrev Col := Fin 528

namespace Form
variable {t : Chart} {u : Index} (h : Form t u)
include h

theorem col_ok (i : Col) :
    t.grade i.val < 8 ∧ t.grade i.val = SymFourth.groupAt i.val ∧
    t.labels i.val = pairMark (row Tables.cols i.val) ∧
    read u.back i.val < t.width (t.grade i.val) ∧
    t.col (t.grade i.val) (read u.back i.val) = i.val := by
  have e := each h.columns _ i.isLt
  simpa only [columnTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using e

theorem len_ok {g : ℕ} (hg : g<8) : t.len g ≤ 29 := by
  have v := each h.groups _ hg
  simp only [groupTest,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.1.1.1

theorem member {g : ℕ} (hg : g<8) (k : Fin (t.width g)) :
    t.col g k.val < 528 ∧ t.grade (t.col g k.val) = g ∧
    read u.back (t.col g k.val) = k.val := by
  have v := each h.groups _ hg
  simp only [groupTest,Bool.and_eq_true] at v
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using each v.1.1.2 _ k.isLt

theorem pivot {g : ℕ} (hg : g<8) (r : Fin (t.len g)) :
    t.pivot g r.val < 128 ∧ t.grade (t.pivot g r.val) = g := by
  have v := each h.groups _ hg
  simp only [groupTest,Bool.and_eq_true] at v
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using each v.1.2 _ r.isLt

theorem sum {M : Type} [AddCommMonoid M] (i : Col) (f : ℕ → M)
    (hf : ∀ j : Col, t.grade j.val ≠ t.grade i.val → f j.val = 0) :
    (∑ k : Fin (t.width (t.grade i.val)), f (t.col (t.grade i.val) k.val)) =
    ∑ j : Col, f j.val := by
  let g := t.grade i.val
  have hg := (h.col_ok i).1
  let c : Fin (t.width g) → Col := fun k => ⟨_,(h.member hg k).1⟩
  symm
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : Col => t.grade j.val = g),
    Finset.sum_eq_zero (s:=Finset.univ.filter (fun j : Col => ¬t.grade j.val = g))
      (fun j hj => hf j (Finset.mem_filter.mp hj).2),add_zero]
  symm
  refine Finset.sum_bij' (fun k _ => c k)
    (fun j hj => (⟨read u.back j.val, by
      rw [← (Finset.mem_filter.mp hj).2]
      exact (h.col_ok j).2.2.2.1⟩ : Fin (t.width g))) ?_ ?_ ?_ ?_ ?_
  · exact fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h.member hg k).2.1⟩
  · exact fun _ _ => Finset.mem_univ _
  · exact fun k _ => Fin.ext (h.member hg k).2.2
  · intro j hj
    apply Fin.ext
    change t.col g (read u.back j.val) = j.val
    rw [← (Finset.mem_filter.mp hj).2]
    exact (h.col_ok j).2.2.2.2
  · exact fun k _ => rfl

end Form
namespace Checked
variable {t : Chart} {u : Index} {d : Data} {m : Shift.Maps} {p : Bool}
    (h : Form t u) (e : Checked t u p d m)
include e

theorem goodH (i : ℕ) (hi : i<10) (k : ℕ) (hk : k<430) :
    small (d.side i k) = true := e.H _ (Nat.zero_le _) (show 430*i+k<4300 by omega)

theorem goodW (i : Col) {r : ℕ} (hr : r < t.len (t.grade i.val)) :
    small (Bank.fetch d.weights (d.off i.val+r)) = true :=
  each (e.W _ (Nat.zero_le _) i.isLt) _ hr

include h

omit h in
theorem trace_eq (i : Col) : d.trace i.val = row (Trace.table p) i.val := by
  have a := (Bool.and_eq_true_iff.mp (e.coeff _ (Nat.zero_le _) i.isLt)).1
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).1

theorem trace_zero (i j : Col) (ne : t.grade j.val ≠ t.grade i.val) :
    read (d.trace i.val) j.val = 0 := by
  have a := (Bool.and_eq_true_iff.mp (e.coeff _ (Nat.zero_le _) i.isLt)).1
  have a := (Bool.and_eq_true_iff.mp a).2
  have b := each h.groups _ (h.col_ok i).1
  simp only [groupTest,Bool.and_eq_true] at b
  have z := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (each b.2 _ j.isLt)).resolve_left
    (fun l => ne (beq_iff_eq.mp l)))
  rw [← beq_iff_eq.mp a,SymHidden.read,Nat.shiftRight_and_distrib,
    show (1024:ℕ) = 2^10 by decide,Nat.and_mod_two_pow]
  change _ &&& read (row u.masks (t.grade i.val)) j.val = 0
  rw [z,Nat.and_zero]

omit h in
theorem left_eq {g : ℕ} (j : Col) (same : t.grade j.val = g) (r : Fin (t.len g)) :
    read (d.left j.val) r.val = SymFourth.rawCoeff p (t.pivot g r.val) j.val := by
  have v := (Bool.and_eq_true_iff.mp (e.coeff _ (Nat.zero_le _) j.isLt)).2
  rw [same] at v
  exact beq_iff_eq.mp (each v _ r.isLt)

omit e in
theorem raw_zero (i j : Col) (ne : t.grade j.val ≠ t.grade i.val)
    (r : Fin (t.len (t.grade i.val))) :
    (SymFourth.rawCoeff p (t.pivot (t.grade i.val) r.val) j.val : F) = 0 := by
  let a := t.pivot (t.grade i.val) r.val
  have k := h.pivot (h.col_ok i).1 r
  have b := (h.col_ok ⟨a,by omega⟩).2.1
  by_contra nz
  have c := SymFourth.graded (p:=p) (r:=⟨a,k.1⟩) (t:=j) nz
  exact ne ((h.col_ok j).2.1.trans (c.symm.trans (b.symm.trans k.2)))

end Checked
end SP03.SymPower
end
