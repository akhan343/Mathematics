module
public import SP03.SymAffineHighFourCheck
public import SP03.SymAffineHighBlock
public import SP03.SymAffineNextFullBasis

/-! Assemble the full quartic actions from the solved rows, retained
words and lower-order commutations. No independence hypothesis on the
retained representatives is needed. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber MvPolynomial
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row between digit)
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def A3 (j : ℕ) := image (word (Third.kept j))
def A4 (j : ℕ) := image (word (decode 5 (row Words.low (1569+j))))

namespace Quartic
open Next.Full (n p N Keys order ordered named value suffixTest)

variable {pivs out : Keys} {B : Actions} {codes : ℕ → ℕ}

def solved (pivs out : Keys) : Prop := ∀ t : Fin n,
    Next.Full.value pivs t.val = ∑ r : Fin 1854, (digit (out r.val) t.val : k) • image (four r)

def valid (B : Actions) (i j : ℕ) : Prop :=
  g (name i) * A3 j = eval 1854 (row (B i) j) A4

def label (codes : ℕ → ℕ) (i j : ℕ) := (codes i >>> (16*j)) % 65536

theorem direct {i j : ℕ} (sol : solved pivs out)
    (words : between 0 1854 (named pivs))
    (e : test pivs out B (codes i) i j = true) (h : label codes i j < N) :
    valid B i j := by
  let t := label codes i j
  unfold label at h
  simp only [test,ite_eq_left h,Bool.and_eq_true,beq_iff_eq] at e
  unfold valid
  change g (name i) * image (word (Third.kept j)) = _
  rw [← anchor_image]
  change image (word (Marked.anchor (name i) :: Third.kept j)) = _
  rw [ordered,e.1]
  have ht := e.2
  split at ht
  · rename_i hi
    exact (sol ⟨t,hi⟩).trans (Finset.sum_congr rfl fun r _ => by
      have hr := beq_iff_eq.mp (SymHidden.each ht _ r.isLt)
      change (digit (out r.val) t : k) • image (four r) =
        (lane (row (B i) j) r.val : k) • A4 r.val
      rw [hr]
      rfl)
  change (decide (p ≤ t) && (row (B i) j == unit (t-p))) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  have lt : t-p < 1854 := by change t < p+1854 at h; omega
  have r := beq_iff_eq.mp (words (t-p) (Nat.zero_le _) lt)
  rw [Nat.add_sub_of_le ht.1] at r
  rw [ht.2,eval_unit _ lt]
  exact congrArg (fun l => image (word l)) r.symm

theorem suffix (words : between 0 1854 (named pivs))
    (s : between 0 433 (suffixTest pivs)) (j : ℕ) (hj : j < 433) :
    A4 (1421+j) = A3 j := by
  have a := beq_iff_eq.mp (words (1421+j) (Nat.zero_le _) (by omega))
  have b := beq_iff_eq.mp (s j (Nat.zero_le _) hj)
  exact congrArg (fun l => image (word l)) (a.trans b.symm)

theorem gather (sol : solved pivs out)
    (words : between 0 1854 (named pivs))
    (old : between 0 433 (suffixTest pivs))
    (good : ∀ i<11, Table 433 1854 (B i).toList)
    (rows : ∀ i<11, ∀ j<433, test pivs out B (codes i) i j = true)
    (i : ℕ) (hi : i < 11) (j : ℕ) (hj : j < 433) :
    valid B i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    have z := rows i hi j hj
    by_cases u : label codes i j < N
    · exact direct sol words z u
    let d := (label codes i j-N)/433
    let l := (label codes i j-N)%433
    have hl : l < 433 := Nat.mod_lt _ (by decide)
    unfold label at u
    simp only [test,ite_eq_right u,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at z
    have hs : j < 379 ∧ d < i ∧ 379 ≤ l := z.1.1.1
    have e : Third.kept j = Marked.anchor (name d) :: Third.kept l := z.1.1.2
    have zero : part 0 1421 (row (B i) l) = 0 := z.1.2
    have eq : row (B i) j = product 1854 (part 1421 433 (row (B i) l)) (B d).toList := z.2
    have target := rows i hi l hl
    have lo : label codes i l < N := by
      by_contra h
      unfold label at h
      simp only [test,ite_eq_right h,Bool.and_eq_true,decide_eq_true_eq] at target
      exact (not_lt.mpr hs.2.2) target.1.1.1.1
    have tail : valid B i l := direct sol words target lo
    have g0 : Good (1421+433) (row (B i) l) := row_good (good _ hi) _ hl
    have tr : g (name i) * A3 l = eval 433 (part 1421 433 (row (B i) l)) A3 := by
      refine tail.trans ((upper_eval g0 zero A4).trans ?_)
      exact eval_congr (fun _ _ => rfl) (suffix words old)
    have eq0 : A3 j = g (name d) * A3 l := by
      rw [A3,e]
      exact anchor_image _ _
    have hd := hs.2.1.trans hi
    rw [valid,eq0,mul_left_comm,tr,eq]
    exact Dense.action (good d hd) _ A3 A4 (fun r hr => ih d hs.2.1 hd r hr) (by decide)
      (part_ok g0 (le_refl _)).1

#print axioms gather
end Quartic
end SP03.SymAffine.High
end
