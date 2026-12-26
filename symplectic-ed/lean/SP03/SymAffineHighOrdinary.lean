module
public import SP03.SymAffineHighQuintic
public import SP03.SymAffineHighSolve

/-! Lift the solved ordered slots to all six actions needed at the next
degree. Products in the wrong order are obtained by a single interchange
and use a strictly earlier outer factor. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row)
open Quartic (Actions)
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

def A5 := Quintic.X5 ∘ Quintic.free

namespace Quintic

def pos (i : ℕ) := if i=0 then 3816 else if i=1 then 2395 else if i=2 then 1353
  else if i=3 then 639 else if i=4 then 205 else if i=5 then 6 else 0

theorem slot (i : ℕ) (hi : i < 7) (t : ℕ) (ht : t < cut i) :
    X5 (pos i + t) = x i * A4 t := by
  interval_cases i <;>
    simp [X5,Plan.slots,plan,cut,pos] at ht ⊢ <;>
    split_ifs <;> first | omega | (congr 2; omega)

theorem A5_tail (t : ℕ) (ht : t < 1854) : A5 (2372+t) = A4 t := by
  have h : free (2372+t) = pos 0 + t := by unfold free pos; split_ifs <;> omega
  rw [A5,Function.comp_apply,h,slot 0 (by decide) t ht,x,ite_eq_left rfl,one_mul]

def entry (T : Array ℕ) (r : ℕ) :=
  if r < 1293 then row T r else if r < 1308 then unit (r-1293)
  else if r < 1313 then row T (r-15) else if r < 1315 then unit (r-1298)
  else if r < 1316 then row T (r-17) else if r < 1353 then unit (r-1299)
  else if r < 1498 then row T (r-54) else unit (r-1444)

def lead (t : ℕ) := if t < 6 then 6 else if t < 199 then 5 else if t < 434 then 4
  else if t < 714 then 3 else if t < 1042 then 2 else if t < 1421 then 1 else 0

def mulTest (B D : Actions) (T : Array ℕ) (code i t : ℕ) :=
  let w := row (D i) t
  if t < cut i then w == entry T (pos i + t)
  else
    let j := lead t
    let l := t - cut (j+1)
    let v := row (B (i-1)) l
    if j=0 then w == glue 2372 0 v
    else
      let r := (code >>> (11*l)) % 2048
      if r < 1854 then (v == unit r) && (w == row (D j) r)
      else w == product 4226 v (D j).toList

def Reduced (T : Array ℕ) :=
  ∀ i<1444, X5 (pivot i) = eval 4226 (row T i) A5

variable {B D : Actions} {T : Array ℕ} {code : ℕ → ℕ}

theorem entry_ok (h : Reduced T) (r : ℕ) (hr : r < 5670) :
    X5 r = eval 4226 (entry T r) A5 := by
  have piv (i : ℕ) (hi : i<1444) (e : pivot i = r) :
      X5 r = eval 4226 (row T i) A5 := e ▸ h i hi
  have keep (i : ℕ) (hi : i<4226) (e : free i = r) :
      X5 r = eval 4226 (unit i) A5 := by rw [eval_unit _ hi,← e]; rfl
  unfold entry
  split_ifs
  · exact piv _ (by omega) (by unfold pivot;split_ifs; omega)
  · exact keep _ (by omega) (by unfold free;split_ifs <;> omega)
  · exact piv _ (by omega) (by unfold pivot;split_ifs <;> omega)
  · exact keep _ (by omega) (by unfold free;split_ifs <;> omega)
  · exact piv _ (by omega) (by unfold pivot;split_ifs <;> omega)
  · exact keep _ (by omega) (by unfold free;split_ifs <;> omega)
  · exact piv _ (by omega) (by unfold pivot;split_ifs <;> omega)
  exact keep _ (by omega) (by unfold free;split_ifs <;> omega)

theorem pos_ok (i : ℕ) (hi : i < 7) : pos i + cut i ≤ 5670 := by
  interval_cases i <;> decide

theorem lead_ok {i t : ℕ} (hi : i < 7) (l : ¬ t < cut i) (u : t < 1854) :
    lead t < i ∧ cut (lead t+1) ≤ t ∧ t < cut (lead t) ∧ start (lead t) = 0 := by
  interval_cases i <;> simp [cut] at l <;>
    unfold lead <;> split_ifs <;> first | omega | (simp [cut,start]; omega)

def Acting (D : Actions) :=
  ∀ i, 0 < i → i < 7 → ∀ t<1854, x i * A4 t = eval 4226 (row (D i) t) A5

theorem mul_ok (h : Correct B) (r : Reduced T)
    (good : ∀ i, 0 < i → i<7 → Table 1854 4226 (D i).toList)
    (test : ∀ i, 0 < i → i<7 → ∀ t<1854, mulTest B D T (code i) i t = true) :
    Acting D := by
  intro i hi ui t ut
  induction i using Nat.strong_induction_on generalizing t with
  | ind i ih =>
    have e := test i hi ui t ut
    by_cases s : t < cut i
    · simp only [mulTest,ite_eq_left s,beq_iff_eq] at e
      rw [e,← slot _ ui _ s]
      exact entry_ok r _ ((Nat.add_lt_add_left s _).trans_le (pos_ok i ui))
    let j := lead t
    let l := t - cut (j+1)
    obtain ⟨lt,a,b,c⟩ := lead_ok ui s ut
    change j < i at lt
    change cut (j+1) ≤ t at a
    change t < cut j at b
    change start j = 0 at c
    have hl : l < cut j - cut (j+1) := by unfold l; omega
    have lo := (limits j (by omega)).2.2
    have u : l < 433 := by omega
    have f := first j (by omega) l hl
    rw [c,zero_add,show cut (j+1)+l=t by unfold l; omega] at f
    rw [f,mul_left_comm,h.step hi (by omega) u]
    have v := row_good (h.table (i-1) (by omega)) l u
    simp only [mulTest,ite_eq_right s] at e
    by_cases z : j=0
    · have a : row (D i) t = glue 2372 0 (row (B (i-1)) l) := by
        unfold j at z
        simpa only [ite_eq_left z,beq_iff_eq] using e
      rw [z,x,ite_eq_left rfl,one_mul,a]
      refine Eq.symm ((eval_glue (good_zero 2372) v A5).trans ?_)
      rw [eval_zero,zero_add]
      exact eval_congr (fun _ _ => rfl) A5_tail
    have zj : ¬lead t = 0 := z
    simp only [ite_eq_right zj] at e
    split at e
    next hk =>
      rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at e
      rw [A,e.1,eval_unit _ hk,e.2]
      exact ih j lt (by omega) (by omega) _ hk
    rw [beq_iff_eq] at e
    rw [e]
    exact Dense.action (good j (by omega) (by omega)) _ A4 A5
      (ih j lt (by omega) (by omega)) (by decide) v

#print axioms mul_ok
end Quintic
end SP03.SymAffine.High
end
