import KE01.Adaptive

/-! # Simultaneous comparison and size success on the entire trial

The constructors prescribe exactly the descending terminal and interior
schedule. Their local hypotheses concern only the probe inverse matrices. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower.Trial
open KE01.Stack
variable {Ω : Type} [Fintype Ω] {n i j : ℕ} (D : Trial n)

inductive Built : {Ω : Type} → [Fintype Ω] → Stage Ω n → ℕ → ℕ → Prop
  | first {z : D.EndInput Unit} (hz : D.EndReady seed D.J z) :
    Built (D.terminal seed D.J z) D.T D.J
  | descend {Ω : Type} [Fintype Ω] {p : Stage Ω n} {j : ℕ} {z : D.EndInput Ω}
      (prev : Built p D.T (j+1)) (hz : D.EndReady p.toTape j z) :
    Built (D.terminal p.toTape j z) D.T j
  | step {Ω : Type} [Fintype Ω] {p : Stage Ω n} {i : ℕ} {z : D.InnerInput Ω}
      (hi : i < D.T) (prev : Built p (i+1) 0) (hz : D.InnerReady p i z) :
    Built (D.inner p i z) i 0

def losses (i j : ℕ) := 6*(D.J+1-j) + 5*(D.T-i)

theorem certified {p : Stage Ω n} (h : D.Built p i j) :
    j ≤ D.J ∧ D.Certified p i j (D.losses i j) := by
  induction h with
  | first hz =>
    refine ⟨le_rfl,?_⟩
    rw [show D.losses D.T D.J = 0+6 by unfold losses; omega]
    exact D.terminal_valid D.seed_alive hz
  | @descend Ω _ p j z prev hz ih =>
    refine ⟨by omega,?_⟩
    rw [show D.losses D.T j = D.losses D.T (j+1) + 6 by unfold losses; omega]
    exact D.terminal_valid ih.2.alive hz
  | @step Ω _ p i z hi prev hz ih =>
    refine ⟨by omega,?_⟩
    rw [show D.losses i 0 = D.losses (i+1) 0 + 5 by unfold losses; omega]
    exact D.inner_valid hi ih.2 hz

theorem losses_le : D.losses 0 0 + 1 ≤ 100*D.L := by
  have hj := D.hJ
  have ht := D.Tle
  have hl := D.hL
  unfold losses
  omega

theorem point {p : Stage Ω n} (h : D.Built p i j) (w : Ω) (hw : p.pass w) :
    p.U.Point (D.X i) (D.shift i j) w := by
  cases h with
  | first _ =>
    rw [shift,ite_eq_right (lt_irrefl _)]
    exact hw.2.1
  | descend _ _ =>
    rw [shift,ite_eq_right (lt_irrefl _)]
    exact hw.2.1
  | step hi _ _ =>
    rw [X,ite_eq_left hi,shift,ite_eq_left hi]
    exact hw.2.1

theorem caps {p : Stage Ω n} (h : D.Built p 0 0) (w : Ω) (hw : p.pass w) :
    Schedule.Caps D.B D.R D.T D.L (nnz D.A) D.k (p.slots w) := by
  obtain ⟨hs,ht⟩ := (D.certified h).2.slots w hw
  exact ⟨fun i hi => hs i (Nat.zero_le i) hi,ht⟩

theorem root {p : Stage Ω n} (h : D.Built p 0 0) (w : Ω) (hw : p.pass w) :
    p.U.Point D.A D.baseShift w := by
  have hh := D.point h w hw
  have he : D.v 0 = D.baseShift := by
    simp [v,ρ,Schedule.rhoN,min_eq_left D.Rgt.le]
  rw [D.zero_shift 0 (Nat.zero_le _),he,X,ite_eq_left (show 0 < D.T from D.Tpos)] at hh
  exact hh

/-- The original, normalized trial law assigns the stated mass to all
spectral comparisons and caps holding simultaneously. The tests need
not decide the analytical predicate p.pass. -/
theorem probability {p : Stage Ω n} (h : D.Built p 0 0) [DecidablePred p.pass] :
    totalMass p.law = 1 ∧
    1 - D.losses 0 0 * allowance D.L ≤ ∑ w with p.pass w, p.law.mass w ∧
    ∀ w, p.pass w → p.U.Point D.A D.baseShift w ∧
      Schedule.Caps D.B D.R D.T D.L (nnz D.A) D.k (p.slots w) := by
  obtain ⟨q,hdom,hm,_,hpass⟩ := (D.certified h).2.live
  exact ⟨(D.certified h).2.full,hm.trans (hdom.event p.pass hpass),
    fun w hw => ⟨D.root h w hw,D.caps h w hw⟩⟩

end KE01.TracePower.Trial
