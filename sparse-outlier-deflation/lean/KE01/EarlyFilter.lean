import KE01.EarlyStep
import KE01.PowerApplyBoost
import KE01.EarlyBound

/-! Composing the initialization, second sample and independent power-filter
sketch. All padded bits outside the active row count are deterministic. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Early
open Power Switch Stack Recursive

namespace Pad
variable {α β : Type} [Fintype α] [Fintype β] {n m : ℕ}

def pushed (p : History α) (f : α → β) : History β where
  mass y := ∑ x, if f x = y then p.mass x else 0
  nn _ := sum_nonneg fun x _ => by split <;> simp [p.nn x]
  total := by rw [sum_comm]; simpa using p.total

theorem total (p : History α) (f : α → β) :
    totalMass (pushed p f) = totalMass p := by
  simp only [totalMass,History.avg,pushed,mul_one]
  rw [sum_comm]
  simp

theorem mono {p q : History α} (h : Dominated p q) (f : α → β) :
    Dominated (pushed p f) (pushed q f) :=
  fun _ => sum_le_sum fun x _ => by split <;> simp [h x]

theorem support {p : History α} {f : α → β} (y : β) (hy : 0 < (pushed p f).mass y) :
    ∃ x, 0 < p.mass x ∧ f x = y := by
  by_contra! hh
  refine (not_le.mpr hy) (sum_nonpos ?_)
  intro x _
  split
  next h => exact le_of_not_gt fun hp => hh x hp h
  next => exact le_rfl

def castBits (n : ℕ) (w : Bits m) : Bits n :=
  fun i => if h : i.val < m then w ⟨i.val,h⟩ else false

def pad (n : ℕ) (w : FastEmbed.Ω m) : FastEmbed.Ω n :=
  (castBits _ w.1,castBits _ w.2)

theorem recover (hm : m ≤ n) (w : FastEmbed.Ω m) : pad m (pad n w) = w := by
  have ho : FastEmbed.order m ≤ FastEmbed.order n :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 hm)
  have he (y : Bits (FastEmbed.order m)) :
      castBits (FastEmbed.order m) (castBits (FastEmbed.order n) y) = y := by
    funext i
    simp [castBits, i.isLt, lt_of_lt_of_le i.isLt ho]
  exact Prod.ext (he w.1) (he w.2)

end Pad

variable {n i j r : ℕ}
namespace Params
variable (p : Params n) (e : State n)

def width (e : State n) (w : e.Ω) := selected (e.U.row.z w)
def coins (w : e.Ω) := Pad.pushed (FastEmbed.law (width e w) p.k p.L) (Pad.pad n)

def boostAt (v : ℝ) (w : e.Ω × FastEmbed.Ω n) :=
  PowerApply.boosted (e.U.core p.A w.1) p.k p.L v (Pad.pad (width e w.1) w.2)

def bitCost (L m : ℕ) := (2*m+1)*(2*L+1) + (2*L+4)

def filtered (v : ℝ) : State n :=
  { Ω := e.Ω × FastEmbed.Ω n
    inst := inferInstance
    law := branch e.law (p.coins e)
    U := e.U.lift _
    f := fun w => (p.boostAt e v w).val
    clear := fun w => e.clear w.1
    ops := fun w => e.ops w.1 + if e.clear w.1 then
      (p.boostAt e v w).ops + bitCost p.L (width e w.1) else 0 }

variable {p e} {v b : ℝ}

theorem filtered_safe (h : p.Safe e) (hv : 0 < v) : p.Safe (p.filtered e v) := by
  refine ⟨?_,fun w => h.row w.1,fun w => h.col w.1,?_⟩
  · refine (branch_total _ _ ?_).trans h.full
    intro w
    exact (Pad.total _ _).trans (FastEmbed.total _ _ _)
  intro w
  exact (PowerApply.boosted_work (e.U.core p.A w.1) (Pad.pad (width e w.1) w.2) hv p.d.hk
    ((select_le _).trans p.dim) p.hL).1


theorem filtered_good (h : p.Good e v b r) (hv : 0 < v) (hs : sv p.A p.k ^ 2 ≤ v) :
    p.Good (p.filtered e v) v b (r+1) := by
  refine ⟨filtered_safe h.toSafe hv,?_⟩
  obtain ⟨q,hq,hm,hU,hpass⟩ := h.live
  have local_good (w : e.Ω) : ∃ f : History (FastEmbed.Ω n),
      Dominated f (p.coins e w) ∧ 1 - allowance p.L ≤ totalMass f ∧
      ∀ z, 0 < q.mass w → 0 < f.mass z →
        Accurate (primal (e.U.core p.A w) v) (p.boostAt e v (w,z)).val.mat (theta p.L) := by
    by_cases hw : 0 < q.mass w
    · have hc : width e w ≤ n := select_le _
      obtain ⟨a,ha,hb,hsucc⟩ := PowerApply.boosted_success hv p.d.hk (hc.trans p.dim) p.hL hs
        (hU.rows.approx _ hw) (hU.dual _ hw)
      refine ⟨Pad.pushed a (Pad.pad n),Pad.mono ha _,hb.trans_eq (Pad.total _ _).symm,?_⟩
      intro z _ hz
      obtain ⟨x,hx,rfl⟩ := Pad.support z hz
      unfold boostAt
      dsimp only
      rw [Pad.recover hc x]
      exact hsucc _ hx
    · refine ⟨p.coins e w,fun _ => le_rfl,?_,fun _ h' => False.elim (hw h')⟩
      rw [coins,Pad.total, FastEmbed.total]
      exact sub_le_self _ (allowance_nn _)
  choose a ha hb hap using local_good
  refine ⟨branch q a,hq.branch_mono ha,?_,hU.lift a,?_⟩
  · have ht := branch_loss (p:=q) (q:=a) (allowance_nn p.L) (fun w _ => hb w)
    exact p.D.add_loss (s:=1) hm (by rw [Nat.cast_one, one_mul]; exact ht)
  intro w hw
  obtain ⟨h₁,h₂⟩ := branch_pos hw
  exact ⟨(hpass _ h₁).1,hap _ _ h₁ h₂⟩

def before (p : Params n) := p.initial.draw p.warm
def first (p : Params n) := p.filtered p.before (p.v p.T)
def chargeLoss (p : Params n) := p.D.losses 0 0 + 5 + 1

theorem before_good (p : Params n) :
    p.Good p.before (p.v p.T) 1 (p.D.losses 0 0 + 5) :=
  p.initial.good p.warm_good

theorem first_good (p : Params n) : p.Good p.first (p.v p.T) (p.γ p.T) p.chargeLoss := by
  rw [p.γlast]
  apply filtered_good p.before_good (p.shift _)
  refine (le_mul_of_one_le_left (sq_nonneg _) ?_).trans (p.tail p.T)
  rw [p.ρlast]
  exact_mod_cast p.Rgt.le

def run (p : Params n) : ℕ → State n
  | 0 => p.first
  | r+1 => (p.edge (p.T-(r+1))).draw (run p r)

theorem run_good (p : Params n) (r : ℕ) (hr : r ≤ p.T) :
    p.Good (p.run r) (p.v (p.T-r)) (p.γ (p.T-r)) (p.chargeLoss + 5*r) := by
  induction r with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,run] using p.first_good
  | succ r ih =>
    rw [show p.chargeLoss + 5*(r+1) = (p.chargeLoss + 5*r)+5 by omega,run]
    apply (p.edge (p.T-(r+1))).good
    have ht := ih (by omega)
    rw [show p.T-r = p.T-(r+1)+1 by omega] at ht
    exact ht

def bank (p : Params n) := p.run p.T
def lost (p : Params n) := p.chargeLoss + 5*p.T

theorem bank_good (p : Params n) :
    p.Good p.bank p.u (p.γ 0) p.lost := by
  simpa only [Nat.sub_self,p.start,bank,lost] using p.run_good p.T le_rfl

def inverse (p : Params n) := p.raw p.bank p.u

theorem solve_correct (p : Params n) :
    totalMass p.bank.law = 1 ∧ (∀ w, (p.inverse w).Valid) ∧
    ∃ q : History p.bank.Ω, Dominated q p.bank.law ∧
      1 - p.lost * allowance p.L ≤ totalMass q ∧
      ∀ w, 0 < q.mass w → p.bank.clear w ∧
        Accurate (primal p.A p.u) (p.inverse w).mat (theta p.L) := by
  have h := p.bank_good
  have hs := p.scale_ok 0
  rw [p.start] at hs
  obtain ⟨q,hq,hm,hU,hpass⟩ := h.live
  exact ⟨h.full,h.toSafe.raw_valid hs.positive,q,hq,hm,fun w hw =>
    ⟨(hpass _ hw).1,raw_good h.toSafe hs q hU w hw (hpass _ hw).2⟩⟩

end Params
end KE01.TracePower.Early
