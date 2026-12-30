import KE01.Execution
import KE01.ScheduleKernels

/-! From the adaptive law to the physical test. A trial that exceeds an
integer size cap returns failure. On all other paths the measured kernels
decide continuation and compute and check the proposed answer. -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower
open Power Switch Stack Recursive

structure Input (n : ℕ) where
  A : Mat n
  b : Vec n
  k : ℕ
  κ : ℝ
  ε : ℝ
  hk : 1 ≤ k
  hkn : k < n
  unit : IsUnit A.det
  norm : Normalized A
  bound : 1 ≤ κ
  tail : sv A k ≤ κ * sv A (n-1)
  lo : 0 < ε
  hi : ε < 1/2

namespace Input
variable {n j : ℕ} (d : Input n)
def trial (hj : Reached d.A j) :=
  Trial.ofReached d.hk d.hkn d.unit d.norm d.bound d.tail hj d.lo d.hi (by decide : 2 ≤ 2000000)

theorem context (hj : Reached d.A j) : (d.trial hj).Context j :=
  Trial.context_of_reached d.hk d.hkn d.unit d.norm d.bound d.tail hj d.lo d.hi

abbrev bank (hj : Reached d.A j) := (d.trial hj).experiment

theorem valid (hj : Reached d.A j) : (d.trial hj).Valid (d.bank hj) 0 0 :=
  Trial.execute (d.context hj)

def inverse (hj : Reached d.A j) :=
  (d.trial hj).raw (d.bank hj).p 0 0 (d.bank hj).f

theorem valid_inverse (hj : Reached d.A j) (w : (d.bank hj).Ω) : (d.inverse hj w).Valid :=
  (d.valid hj).realized.raw_valid (d.context hj) w

theorem accurate (hj : Reached d.A j) (w : (d.bank hj).Ω) (hw : (d.bank hj).p.pass w) :
    Accurate (primal d.A (baseShift (scale n j) d.κ)) (d.inverse hj w).mat
      (theta (budget n j d.ε)) := by
  let D := d.trial hj
  have h := (d.valid hj).realized.raw_correct (d.context hj) w hw
  have hh : D.shift 0 0 = D.baseShift := by
    rw [D.zero_shift 0 (Nat.zero_le _)]
    simp [Trial.v,Trial.ρ,Schedule.rhoN,min_eq_left D.Rgt.le]
  rw [hh] at h
  exact h

abbrev SignBlock (d : Input n) (j : ℕ) := Trials (budget n j d.ε) n
abbrev Draw (hj : Reached d.A j) := (d.bank hj).Ω × d.SignBlock j

def law (hj : Reached d.A j) : History (d.Draw hj) :=
  branch (d.bank hj).p.law (fun _ => draws (1000*budget n j d.ε) n)

theorem full (hj : Reached d.A j) : totalMass (d.law hj) = 1 := by
  refine (branch_total _ _ ?_).trans ((d.trial hj).probability (d.valid hj).built).1
  intro _
  simp [totalMass,History.avg,draws]

def check (hj : Reached d.A j) (z : d.Draw hj) :=
  Schedule.checkedOutput d.A (d.inverse hj z.1) (scale n j) d.κ d.ε d.b z.2

def advance (hj : Reached d.A j) (z : d.Draw hj) :=
  (d.bank hj).clear z.1 ∧ (d.check hj z).val.1

def accept (hj : Reached d.A j) (z : d.Draw hj) : Option (Vec n) :=
  if (d.bank hj).clear z.1 ∧ (d.check hj z).val.2.2 then some (d.check hj z).val.2.1 else none

def Correct (x : Vec n) := len2 (d.A *ᵥ x - d.b) ≤ d.ε^2 * len2 d.b

theorem check_spec (hj : Reached d.A j) (z : d.Draw hj) :
    let q := d.inverse hj z.1
    let x := (answer d.A q d.κ (budget n j d.ε) d.b).val
    (d.check hj z).val = (continueTrial d.A q (scale n j) d.κ (budget n j d.ε) z.2, x,
      d.Correct x) := (Schedule.output_spec _ (d.valid_inverse hj z.1) _ _ _ _ z.2).1

theorem next (hj : Reached d.A j) (z : d.Draw hj) (hz : d.advance hj z) : Reached d.A (j+1) := by
  have ha := hz.2
  rw [d.check_spec] at ha
  exact reached_succ hj ha

theorem sound (hj : Reached d.A j) (z : d.Draw hj) (x : Vec n)
    (hx : d.accept hj z = some x) : d.Correct x := by
  unfold accept at hx
  rw [d.check_spec] at hx
  split at hx
  next h => exact (Option.some.inj hx) ▸ h.2
  next => contradiction

def rejected (hj : Reached d.A j) (z : d.Draw hj) : Prop :=
  ¬d.advance hj z ∧ d.accept hj z = none


theorem conditional (hj : Reached d.A j) (w : (d.bank hj).Ω) (hw : (d.bank hj).p.pass w) :
    let L := budget n j d.ε
    (∑ z : d.SignBlock j with d.rejected hj (w,z), (draws (1000*L) n).mass z) ≤ allowance L := by
  intro L
  let q := d.inverse hj w
  let x := (answer d.A q d.κ L d.b).val
  have hn := lt_of_le_of_lt (Nat.zero_le _) d.hkn
  have hs := scale_pos hn j
  obtain ⟨hl,hd,ht,-⟩ := budget_spec hn j d.lo d.hi
  have hh (z : d.SignBlock j) (hz : d.rejected hj (w,z)) :
      ¬continueTrial d.A q (scale n j) d.κ L z ∧ ¬d.Correct x := by
    simpa only [rejected, advance, accept, d.check_spec, (d.valid hj).clear w hw, true_and,
      ite_eq_right_iff, reduceCtorEq, imp_false] using hz
  by_cases ha : scale n j ≤ sv d.A (n-1)^2
  · have hx : d.Correct x := answer_correct d.unit hs d.bound hl ht ha
      (d.valid_inverse hj w) (d.accurate hj w hw) d.b
    rw [sum_eq_zero (fun z hz => False.elim ((hh z (mem_filter.mp hz).2).2 hx))]
    unfold allowance
    positivity
  · refine le_trans ?_ (trial_failure hn hs (le_of_not_ge ha) hl hd
      (test_correct hs d.bound hl (d.accurate hj w hw)))
    exact sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (hh z (mem_filter.mp hz).2).1⟩)
      (fun z _ _ => (draws (1000*L) n).nn z)

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem avg_flag {Ω : Type} [Fintype Ω] (p : History Ω) (E : Ω → Prop) :
    p.avg (fun w => flag (E w)) = ∑ w with E w, p.mass w := by
  simp [History.avg,flag,sum_filter]


theorem rejected_mass (hj : Reached d.A j) :
    (d.law hj).avg (fun z => flag (d.rejected hj z)) ≤
      ((d.trial hj).losses 0 0 + 1 : ℝ) * allowance (budget n j d.ε) := by
  let L := budget n j d.ε
  let p := (d.bank hj).p
  let q := draws (1000*L) n
  obtain ⟨ht,hp,-⟩ := (d.trial hj).probability (d.valid hj).built
  have hb : p.law.avg (fun w => flag (¬p.pass w)) ≤
      ((d.trial hj).losses 0 0:ℝ) * allowance L := by
    have hu : p.law.avg (fun w => flag (¬p.pass w)) + p.law.avg (fun w => flag (p.pass w)) = 1 := by
      rw [← History.add]
      change p.law.avg (fun _ => 1) = 1 at ht
      refine Eq.trans (congrArg p.law.avg ?_) ht
      funext w
      by_cases h : p.pass w <;> simp [flag,h]
    rw [avg_flag p.law p.pass] at hu
    change 1 - ((d.trial hj).losses 0 0:ℝ) * allowance L ≤ ∑ w with p.pass w, p.law.mass w at hp
    linarith only [hu,hp]
  rw [law, branch_avg]
  calc
    _ ≤ p.law.avg (fun w => flag (¬p.pass w) + allowance L) := by
      apply History.mono
      intro w
      by_cases h : p.pass w
      · rw [show flag (¬p.pass w) = 0 by simp [flag,h],zero_add,avg_flag]
        exact d.conditional hj w h
      · rw [show flag (¬p.pass w) = 1 by simp [flag,h]]
        refine le_trans (b := (1:ℝ)) ?_ (le_add_of_nonneg_right (by unfold allowance; positivity))
        refine le_trans ?_ (q.const zero_le_one)
        apply History.mono
        intro z
        unfold flag
        split <;> norm_num
    _ ≤ _ := by
      rw [History.add,add_mul,one_mul]
      exact add_le_add hb (p.law.const (by unfold allowance; positivity))

def risk (j : ℕ) := 1 / (100*((j:ℝ)+1))

theorem risk_bound (hj : Reached d.A j) :
    (d.law hj).avg (fun z => flag (d.rejected hj z)) ≤ risk j - risk (j+1) := by
  let D := d.trial hj
  have hb : (D.losses 0 0:ℝ) + 1 ≤ 100*D.L := by exact_mod_cast D.losses_le
  have hl : (j:ℝ)+2 ≤ D.L := by
    exact_mod_cast (show j+2 ≤ D.L by change j+2 ≤ 10+j+Cubic.doublings n d.ε; omega)
  have hp : (1:ℝ) ≤ D.L := by linarith
  have hv : (0:ℝ) < D.L := by linarith
  refine (d.rejected_mass hj).trans ((mul_le_mul_of_nonneg_right hb
    (show 0 ≤ allowance D.L by unfold allowance; positivity)).trans ?_)
  rw [risk, risk, Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℝ)+1 = 2 by norm_num]
  rw [show 1/(100*((j:ℝ)+1))-1/(100*(j+2)) =
      1/(100*((j:ℝ)+1)*(j+2)) by field_simp; ring]
  unfold allowance
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 100 * (D.L:ℝ) * (100 * D.L * D.L) := by gcongr; linarith
    _ = 10000 * (D.L:ℝ)^3 := by ring
    _ ≤ _ := by gcongr <;> norm_num

end Input
end KE01.TracePower
