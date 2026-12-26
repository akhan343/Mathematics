module
public import SP03.SymFourthRoute
public import SP03.SymFourthMonomial

/-! A certificate gives an explicit homogeneous ideal membership.
First sum the weighted pivot rows at each multiplier. Next group all
terms by monomial. The residue tests leave just the desired pure power. -/
@[expose] public section
noncomputable section
namespace SP03.SymFourth
open MvPolynomial SymHidden SymBoundary SymFlag Layout Fast
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def groupFin (a : Layout) (i : ℕ) : Group := ⟨a.group i,Nat.mod_lt _ (by decide)⟩

def sourcePoly (a : Layout) (b : Basis) (w : Witness) (j : ℕ) (z : a.Sources) : R :=
  let i := z.1.val
  let g := a.group i
  let k := z.2.val
  (digit (w.entry a i g k) j : F) • (wordPoly a.degree (a.word i) * b.term g k)

namespace Solved
variable {a : Layout} {b : Basis} {w : Witness} {p : Bool} {m : ℕ}
    (h : Routed a) (s : Solved a b w)

include s

theorem shape_ok (g : Group) :
    a.width g.val = b.width g.val ∧
    ∀ k < a.width g.val, Form 2 (get a.pairSigs g.val k) (b.term g.val k) := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (each s.shape _ g.isLt)
  refine ⟨beq_iff_eq.mp u,fun k hk => ?_⟩
  rw [beq_iff_eq.mp (each v k hk)]
  exact pair_form _ _ _

theorem entry_ok (j : ℕ) (hj : j < 96) (i : Fin a.n) (g : Group)
    (k : ℕ) (hk : k < a.width g.val) :
    digit (w.entry a i.val g.val k) j =
      ∑ r : Root, read (b.coeff g.val k) r.val *
        digit (chunk a.lanes (17-r.val) (w.right i.val)) j ∧
    digit (w.entry a i.val g.val k) j ≤ limit := by
  obtain ⟨mask,cols⟩ := Bool.and_eq_true_iff.mp s.left
  rw [Witness.entry,beq_iff_eq.mp (each (each cols _ g.isLt) k hk)]
  exact dot_digit _ _ _ (good mask (beq_iff_eq.mp (s.right _ (Nat.zero_le _) i.isLt))) _ hj

include h

theorem multiply (j : Fin a.lanes) (i : Fin a.n) :
    (∑ k : Fin (a.size i.val), sourcePoly a b w j.val ⟨i,k⟩) =
      ∑ r : Root, (digit (chunk a.lanes (17-r.val) (w.right i.val)) j.val : F) •
        (wordPoly a.degree (a.word i.val) * b.eqn (groupFin a i.val) r) := by
  let g := groupFin a i.val
  have hj := j.isLt.trans_le h.basic_ok.2
  have ex (g : Group) (r : Root) :
      b.eqn g r = ∑ k : Fin (a.width g.val),
        (read (b.coeff g.val k.val) r.val : F) • b.term g.val k.val := by
    rw [(s.shape_ok g).1]; rfl
  simp only [ex,Finset.mul_sum,Finset.smul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Root))]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [sourcePoly]
  erw [(s.entry_ok _ hj i g k.val k.isLt).1,Nat.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro r _
  erw [Nat.cast_mul,mul_comm,mul_smul_comm,smul_smul]
  rfl

theorem source_mem (hb : b.Sound p m) (j : Fin a.lanes) :
    (∑ z : a.Sources, sourcePoly a b w j.val z) ∈ cut p (a.degree+2) m := by
  rw [Fintype.sum_sigma]
  apply Submodule.sum_mem
  intro i _
  rw [s.multiply h j i]
  exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (word_mul (hb _ r) _ _))

theorem output_eq (j : Fin a.lanes) (t : Fin a.count) (r : Fin (a.ways t.val)) :
    sourcePoly a b w j.val (h.source ⟨t,r⟩) =
      (digit (w.product a t.val r.val) j.val : F) • value (a.sig t.val) := by
  let z : a.Outputs := ⟨t,r⟩
  let i := (h.source z).1
  let g := groupFin a i.val
  let k := (h.source z).2
  have f : Form a.degree (a.mono i.val) (wordPoly a.degree (a.word i.val)) := by
    rw [h.source_ok i]; exact word_form _ _
  have e := (f.mul ((s.shape_ok g).2 k.val k.isLt)).eq h.basic_ok.1
  have same : a.mono i.val + get a.pairSigs g.val k.val = a.sig t.val := h.sig_ok z
  rw [same] at e
  rw [e]
  dsimp only [sourcePoly,Witness.product,Routed.source]
  rw [(h.slot_ok t r).2.1]
  rfl

theorem output_sum (j : Fin a.lanes) (t : Fin a.count) :
    (∑ r : Fin (a.ways t.val), sourcePoly a b w j.val (h.source ⟨t,r⟩)) =
      (if row a.goal j.val = t.val then (1:F) else 0) • value (a.sig t.val) := by
  have bounded (r : Fin (a.ways t.val)) (v : ℕ) (hv : v < 96) :
      digit (w.product a t.val r.val) v ≤ limit := by
    obtain ⟨hi,_,hk,_⟩ := h.slot_ok t r
    exact (s.entry_ok v hv ⟨_,hi⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ _ hk).2
  have check := residue_ok (s.sums t.val (Nat.zero_le _) t.isLt) (h.row_ok t).2.2.1
    bounded j.val j.isLt (j.isLt.trans_le h.basic_ok.2)
  have same : a.lane t.val = j.val ↔ row a.goal j.val = t.val := by
    constructor
    · intro e
      rw [← e]
      exact (h.row_ok t).2.1 (by rw [e]; exact j.isLt)
    · intro e; rw [← e]; exact (h.goal_ok j).2.1
  simp_rw [s.output_eq h j t,← Finset.sum_smul,check,same]

theorem pure_mem (hb : b.Sound p m) (j : Fin a.lanes) (i : Letter)
    (hi : i.val = a.start + j.val) :
    (X i : R)^(a.degree+2) ∈ cut p (a.degree+2) m := by
  have v := s.source_mem h hb j
  rw [← h.sum_route,Fintype.sum_sigma] at v
  simp_rw [s.output_sum h j] at v
  obtain ⟨ht,_,eq⟩ := h.goal_ok j
  let t : Fin a.count := ⟨row a.goal j.val,ht⟩
  rw [Finset.sum_eq_single t] at v
  · rw [ite_eq_left (show row a.goal j.val = t.val from rfl),one_smul,
      show a.sig t.val = _ from eq,← hi,(Form.pure i _).eq h.basic_ok.1] at v
    exact v
  · intro x _ ne
    rw [ite_eq_right (show row a.goal j.val ≠ x.val from fun e => ne (Fin.ext e.symm)),
      zero_smul]
  simp

#print axioms pure_mem
end Solved
end SP03.SymFourth
end
