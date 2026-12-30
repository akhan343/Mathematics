import KE01.EarlyFilter
import KE01.Metered

/-! # Adaptive outer loop for a filtered terminal level

The filtered bank supplies a dominated history on which the final
inverse is accurate. The power test draws fresh signs after that bank.
Only a checked Rayleigh witness can advance the scale trial. A return
of a vector, even off the surviving history, requires an explicit test
of the physical residual. The scalar work bounds are proved separately.
-/

noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower
open Power Switch Stack Recursive
variable {n j : ℕ}

namespace Early.Params
variable (p : Params n)

/-- An entire bank history and an independent sign block, including
unused random coordinates on paths stopped by a size test. -/
abbrev Draw := p.bank.Ω × Trials p.L n

def law : History p.Draw :=
  branch p.bank.law (fun _ => draws (1000*p.L) n)

theorem full : totalMass p.law = 1 := by
  refine (branch_total _ _ ?_).trans p.solve_correct.1
  intro _
  simp [totalMass,History.avg,draws]

theorem valid_inverse (w : p.bank.Ω) : (p.inverse w).Valid := p.solve_correct.2.1 w

def check (z : p.Draw) :=
  Schedule.checkedOutput p.A (p.inverse z.1) (scale n p.l) p.κ p.d.ε p.d.b z.2

/-- The output tests are charged only when all preceding size checks
passed. This includes the candidate solution on continuing branches. -/
def charge (z : p.Draw) : ℕ :=
  p.bank.ops z.1 + if p.bank.clear z.1 then (p.check z).ops else 0

def advance (z : p.Draw) : Prop := p.bank.clear z.1 ∧ (p.check z).val.1

def accept (z : p.Draw) : Option (Vec n) :=
  if p.bank.clear z.1 ∧ (p.check z).val.2.2 then some (p.check z).val.2.1 else none

def rejected (z : p.Draw) : Prop := ¬p.advance z ∧ p.accept z = none

theorem check_spec (z : p.Draw) :
    let q := p.inverse z.1
    let x := (answer p.A q p.κ p.L p.d.b).val
    (p.check z).val = (continueTrial p.A q (scale n p.l) p.κ p.L z.2, x,
      p.d.Correct x) :=
  (Schedule.output_spec _ (p.valid_inverse z.1) _ _ _ _ z.2).1

theorem proceed (z : p.Draw) (hz : p.advance z) : Reached p.A (p.l+1) := by
  have ha := hz.2
  rw [p.check_spec] at ha
  exact reached_succ p.reached ha

theorem sound (z : p.Draw) (x : Vec n) (hx : p.accept z = some x) : p.d.Correct x := by
  unfold accept at hx
  rw [p.check_spec] at hx
  split at hx
  next h => exact (Option.some.inj hx) ▸ h.2
  next => contradiction

/-- On a surviving history either a correct solution is ready or the
test finds a continuation witness with high probability. -/
theorem conditional (w : p.bank.Ω) (hc : p.bank.clear w)
    (ha : Accurate (primal p.A p.u) (p.inverse w).mat (theta p.L)) :
    (∑ z : Trials p.L n with p.rejected (w,z), (draws (1000*p.L) n).mass z) ≤
      allowance p.L := by
  let q := p.inverse w
  let x := (answer p.A q p.κ p.L p.d.b).val
  have hs := scale_pos p.positive p.l
  obtain ⟨hl,hd,ht,-⟩ := budget_spec p.positive p.l p.d.lo p.d.hi
  have hh (z : Trials p.L n) (hz : p.rejected (w,z)) :
      ¬continueTrial p.A q (scale n p.l) p.κ p.L z ∧ ¬p.d.Correct x := by
    simpa only [rejected, advance, accept, p.check_spec, hc, true_and,
      ite_eq_right_iff, reduceCtorEq, imp_false] using hz
  by_cases h : scale n p.l ≤ sv p.A (n-1)^2
  · have hx : p.d.Correct x := answer_correct p.d.unit hs p.d.bound hl ht h
      (p.valid_inverse w) ha p.d.b
    rw [sum_eq_zero (fun z hz => False.elim ((hh z (mem_filter.mp hz).2).2 hx))]
    exact allowance_nn p.L
  · refine le_trans ?_ (trial_failure p.positive hs (le_of_not_ge h) hl hd
      (test_correct hs p.d.bound hl ha))
    exact sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (hh z (mem_filter.mp hz).2).1⟩)
      (fun z _ _ => (draws (1000*p.L) n).nn z)


/-- An upper bound of one suffices off the live history. No conditional
normalization is used, even when that history has zero mass. -/
private theorem lift_avg {Ω : Type} [Fintype Ω] {q h : History Ω}
    {δ a : ℝ} (hq : Dominated q h) (hm : 1 - δ ≤ totalMass q)
    (ha : 0 ≤ a) (f : Ω → ℝ) (hf : ∀ w, f w ≤ 1)
    (hl : ∀ w, 0 < q.mass w → f w ≤ a) : h.avg f ≤ δ + a := by
  have he : h.avg f + totalMass q ≤ totalMass h + q.avg (fun _ => a) := by
    unfold totalMass History.avg
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have hh := mul_le_mul_of_nonneg_left (hf w) (sub_nonneg.mpr (hq w))
    have hg : q.mass w * f w ≤ q.mass w * a := by
      rcases (q.nn w).eq_or_lt with hw|hw
      · rw [← hw,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hl w hw) hw.le
    linarith only [hh,hg]
  linarith only [he,hm,q.const ha,total_le h]

theorem rejected_mass :
    p.law.avg (fun z => Input.flag (p.rejected z)) ≤
      ((p.lost:ℝ)+1) * allowance p.L := by
  obtain ⟨q,hq,hm,hs⟩ := p.solve_correct.2.2
  rw [law,branch_avg,add_mul,one_mul]
  apply lift_avg hq hm (allowance_nn p.L)
  · intro w
    refine le_trans ?_ ((draws (1000*p.L) n).const zero_le_one)
    apply History.mono
    intro z
    unfold Input.flag
    split <;> norm_num
  · intro w hw
    rw [Input.avg_flag]
    exact p.conditional w (hs w hw).1 (hs w hw).2

/-- The warm start, sampled top edge, power filter, second chain
and output test all fit the same per-trial failure allowance. -/
theorem lost_le : p.lost + 1 ≤ 100 * p.L := by
  have hj : p.D.J ≤ p.L := p.D.hJ
  have ht : p.D.T ≤ p.L := p.D.Tle
  have hi := p.Tle
  have hl := p.hL
  unfold lost chargeLoss Trial.losses
  omega

theorem risk_bound :
    p.law.avg (fun z => Input.flag (p.rejected z)) ≤
      Input.risk p.l - Input.risk (p.l+1) := by
  have hb : (p.lost:ℝ)+1 ≤ 100*p.L := by exact_mod_cast p.lost_le
  have hl : (p.l:ℝ)+2 ≤ p.L := by
    exact_mod_cast (show p.l+2 ≤ p.L by unfold L budget; omega)
  have hp : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
  have hv : (0:ℝ) < p.L := zero_lt_one.trans_le hp
  refine p.rejected_mass.trans ((mul_le_mul_of_nonneg_right hb (allowance_nn _)).trans ?_)
  rw [Input.risk,Input.risk,Nat.cast_add,Nat.cast_one,add_assoc,
    show (1:ℝ)+1 = 2 by norm_num]
  rw [show 1/(100*((p.l:ℝ)+1))-1/(100*(p.l+2)) =
      1/(100*((p.l:ℝ)+1)*(p.l+2)) by field_simp; ring]
  unfold allowance
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 100 * (p.L:ℝ) * (100 * p.L * p.L) := by gcongr; linarith
    _ = 10000 * (p.L:ℝ)^3 := by ring
    _ ≤ _ := by gcongr <;> norm_num

end Early.Params

namespace Input
variable (d : Input n)

/-- Rebuild the filtered trial at each reached scale. The termination
measure uses the actual condition number solely in the proof. -/
def filteredLoop (hs : d.κ ≤ d.k) (j : ℕ) (hj : Reached d.A j) : Metered n :=
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  .draw p.law p.full p.charge fun z =>
    if h : p.advance z then filteredLoop hs (j+1) (p.proceed z h)
    else .stop (p.accept z)
termination_by d.limit - j
decreasing_by have hidx : j+1 ≤ d.limit := d.bounded (p.proceed z h); omega

theorem filtered_safe (hs : d.κ ≤ d.k) (j : ℕ) (hj : Reached d.A j) :
    (d.filteredLoop hs j hj).erase.Safe d.Correct := by
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  rw [filteredLoop, Metered.erase, Run.Safe]
  intro z
  split
  next h => exact filtered_safe hs (j+1) (p.proceed z h)
  next => exact p.sound z
termination_by d.limit - j
decreasing_by have hidx : j+1 ≤ d.limit := d.bounded (p.proceed z (by assumption)); omega

/-- The entire adaptive loop has small failure mass. Its validity
does not assume that a preconditioner is accurate on every sample. -/
theorem filtered_failure (hs : d.κ ≤ d.k) (j : ℕ) (hj : Reached d.A j) :
    (d.filteredLoop hs j hj).erase.mass (fun z => z = none) ≤ risk j := by
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  rw [filteredLoop, Metered.erase, Run.mass, Run.mean]
  calc
    _ ≤ p.law.avg (fun z => flag (p.rejected z) + risk (j+1)) := by
      apply History.mono
      intro z
      split
      next h =>
        exact (filtered_failure hs (j+1) (p.proceed z h)).trans
          (le_add_of_nonneg_left (by unfold flag; split <;> norm_num))
      next h =>
        change ¬p.advance z at h
        rw [Metered.erase, Run.mean, Early.Params.rejected, and_iff_right h]
        exact le_add_of_nonneg_right (by unfold risk; positivity)
    _ ≤ _ := by
      rw [History.add]
      exact (add_le_add p.risk_bound
        (p.law.const (a:=risk (j+1)) (by unfold risk; positivity))).trans
        (by change risk j - risk (j+1) + risk (j+1) ≤ risk j; linarith)
termination_by d.limit - j
decreasing_by have hidx : j+1 ≤ d.limit := d.bounded (p.proceed z (by assumption)); omega

def filteredSolver (hs : d.κ ≤ d.k) := d.filteredLoop hs 0 (reached_zero d.A)

/-- Safety on all branches and at least 0.99 probability of returning
a correct vector, with the work annotations erased. -/
theorem filtered_success (hs : d.κ ≤ d.k) :
    (d.filteredSolver hs).erase.Safe d.Correct ∧
    99/100 ≤ (d.filteredSolver hs).erase.mass (fun z => ∃ x, z = some x ∧ d.Correct x) := by
  have h : (d.filteredSolver hs).erase.Safe d.Correct :=
    d.filtered_safe hs 0 (reached_zero d.A)
  refine ⟨h, ?_⟩
  rw [Run.correct_mass h]
  have h₁ := d.filtered_failure hs 0 (reached_zero d.A)
  have h₂ := (d.filteredSolver hs).erase.complement (fun z => z = none)
  change (d.filteredSolver hs).erase.mass _ ≤ risk 0 at h₁
  norm_num [risk] at h₁
  linarith only [h₁,h₂]

#print axioms filtered_success

end Input
end KE01.TracePower
