module
public import SP03.SymAffineHighPlan
public import SP03.SymAffineHighFourProof
public import SP03.SymAffineNextResult

/-! Every retained quartic is an invariant times a cubic representative.
This verifies the ordered-slot plan and the vanishing of each selected
degree-five commutator in the marked quotient. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row between segment)
open Quartic (Actions name)
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def x (i : ℕ) : Alg := if i=0 then 1 else g (name (i-1))

namespace Quintic
open Next.Full (p)
open Next.Full.Data (pivs)

def A (B : Actions) (i t : ℕ) := row (B (i-1)) t
def test (j t : ℕ) :=
  if 0 < j ∧ t < cut j - cut (j+1) then
    decode 4 (pivs (p+(cut (j+1)+t))) ==
      Marked.anchor (name (j-1)) :: Third.kept (start j+t)
  else true

theorem words : between 0 (12*433) (fun s => test (s/433) (s%433)) :=
  segment (by decide +kernel)

theorem limits (i : ℕ) (hi : i < 12) :
    cut (i+1) ≤ cut i ∧ cut i ≤ 1854 ∧ start i + (cut i - cut (i+1)) ≤ 433 := by
  interval_cases i <;> decide

theorem first (j : ℕ) (hj : j < 12) (t : ℕ) (ht : t < cut j - cut (j+1)) :
    A4 (cut (j+1)+t) = x j * A3 (start j+t) := by
  have a := limits _ hj
  have lim : cut (j+1)+t < 1854 := by omega
  by_cases h : j=0
  · subst j
    simp only [x,ite_true,one_mul,start,show ¬(0:ℕ)=6 by decide,ite_false,zero_add]
    exact Quartic.suffix Next.Full.words_ok Next.suffix_ok t (by omega)
  have e := words (j*433+t) (Nat.zero_le _) (by omega)
  simp only [show (j*433+t)/433=j by omega,show (j*433+t)%433=t by omega,test,
    ite_eq_left (show 0<j ∧ _ from ⟨by omega,ht⟩),beq_iff_eq] at e
  have eq := beq_iff_eq.mp (Next.Full.words_ok _ (Nat.zero_le _) lim)
  rw [A4,eq,e,x,ite_eq_right h]
  exact anchor_image _ _

def X5 := (plan (fun _ => #[])).slots x A4 12

variable {B : Actions}

structure Correct (B : Actions) : Prop where
  table : ∀ i<11, Table 433 1854 (B i).toList
  action : ∀ i<11, ∀ j<433, Quartic.valid B i j

theorem Correct.step (h : Correct B) {i t : ℕ} (hi : 0 < i) (ui : i < 12) (ht : t < 433) :
    x i * A3 t = eval 1854 (A B i t) A4 := by
  rw [x,ite_eq_right (by omega : ¬i=0)]
  exact h.action _ (by omega) _ ht

theorem Correct.sound (h : Correct B) : (plan B).Sound x A4 12 := by
  refine ⟨rfl,by change 1854 ≤ 16000; decide,fun i hi => (limits i hi).1,?_,?_⟩
  · intro i hi j hj
    exact (slice_table (h.table (i-1) (by omega)) (limits j (by omega)).2.2).1
  intro i hi j hj t ht
  change t < cut j - cut (j+1) at ht
  have lim := limits j (by omega)
  have e := (slice_table (h.table (i-1) (by omega)) lim.2.2).2 t ht
  change x i * A4 (cut (j+1)+t) = _
  rw [first _ (by omega) t ht,mul_left_comm,h.step (by omega) hi (by omega : start j+t<433)]
  exact congrArg (fun w => x j * eval 1854 w A4) (e.trans (index_toList _ _)).symm

theorem Correct.cross_ready (h : Correct B) {i j l : ℕ} (hj : 0<j) (lt : j < i)
    (hi : i<12) (hl : l<433) : (plan B).Ready 12 (cross B i j l) := by
  intro r _
  change Good 1854 _
  unfold cross
  split
  · exact row_good (h.table _ (by omega)) _ hl
  split
  · exact (mix_ok (good_zero _) (row_good (h.table _ (by omega)) _ hl) (by decide)).1
  exact good_zero _

theorem Correct.cross_zero (h : Correct B) {i j l : ℕ} (hj : 0<j) (lt : j < i)
    (hi : i<12) (hl : l<433) : (plan B).sum x A4 12 (cross B i j l) = 0 := by
  let a : Fin 12 := ⟨i,hi⟩
  let b : Fin 12 := ⟨j,by omega⟩
  let z := x j * (x i * A3 l)
  have e (r : Fin 12) :
      x r.val * eval 1854 (cross B i j l r.val) A4 =
        (if r=b then z else 0) + (if r=a then -z else 0) := by
    have eq1 : r=b ↔ r.val=j := Fin.val_inj.symm
    have eq2 : r=a ↔ r.val=i := Fin.val_inj.symm
    simp only [eq1,eq2,cross]
    by_cases hr : r.val = j
    · rw [ite_eq_left hr,ite_eq_left hr,ite_eq_right (by omega : ¬r.val=i),add_zero,hr]
      exact congrArg (x j * ·) (h.step (by omega) hi hl).symm
    rw [ite_eq_right hr,ite_eq_right hr,zero_add]
    by_cases ra : r.val = i
    · have neg : (1008:k) = -1 := by decide +kernel
      rw [ite_eq_left ra,ite_eq_left ra,ra,
        eval_mix (good_zero _) (row_good (h.table (j-1) (by omega)) _ hl)
          (by decide),eval_zero,zero_add]
      change x i * ((1008:k) • eval 1854 (A B j l) A4) = -z
      rw [neg,neg_smul,one_smul,← h.step hj (by omega) hl]
      exact (mul_neg _ _).trans (congrArg Neg.neg (mul_left_comm _ _ _))
    rw [ite_eq_right ra,ite_eq_right ra,eval_zero,mul_zero]
  change ∑ r : Fin 12, x r.val * eval 1854 (cross B i j l r.val) A4 = 0
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_neg_cancel]

theorem slots (B : Actions) (n : ℕ) : (plan B).slots x A4 n =
    (plan (fun _ => #[])).slots x A4 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    rw [Plan.slots,Plan.slots,ih]
    rfl

theorem Correct.relation_zero (h : Correct B) {i j l : ℕ} (hj : 0<j) (lt : j < i)
    (hi : i<12) (hl : l<433) : eval 5670 (relation B i j l) X5 = 0 := by
  have e := (h.sound.fold_ok (le_refl _) (h.cross_ready hj lt hi hl)).2
  rw [size,slots] at e
  exact e.trans (h.cross_zero hj lt hi hl)

#print axioms Correct.relation_zero
end Quintic
end SP03.SymAffine.High
end
