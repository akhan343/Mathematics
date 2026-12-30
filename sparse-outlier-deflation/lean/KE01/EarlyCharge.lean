import KE01.EarlyCost

noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower
open Power Switch Stack Recursive
variable {n : ℕ}

def cubicFund (X : ℝ) (N k : ℕ) (κ : ℝ) :=
  10^2000 * X^200 * ((N:ℝ) * κ + (k:ℝ)^3)

namespace Input
variable (d : Input n)
def fund := cubicFund d.X (nnz d.A) d.k d.κ

theorem fund_lower : (nnz d.A:ℝ)*d.κ + (d.k:ℝ)^3 ≤ d.fund := by
  have : 0 ≤ d.κ := zero_le_one.trans d.bound
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ d.X_one))

theorem fund_nn : 0 ≤ d.fund := by
  have : 0 ≤ d.κ := zero_le_one.trans d.bound
  exact (by positivity : 0 ≤ (nnz d.A:ℝ)*d.κ + (d.k:ℝ)^3).trans d.fund_lower
end Input

namespace Early.Params
variable (p : Params n)

abbrev H := p.D.H (1/3) p.d.fund
abbrev fee := p.D.reserve (1/3) p.d.fund

theorem plan : p.D.Plan p.l 1 (1/3) p.d.fund := by
  refine ⟨p.context,rfl,le_rfl,by norm_num,Or.inr ⟨3,?_,?_⟩⟩
  · exact Real.one_le_rpow (by exact_mod_cast p.d.hk) (by norm_num)
  · rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact (add_le_add (mul_le_mul_of_nonneg_left p.d.bound (by positivity)) le_rfl).trans
      p.d.fund_lower

theorem H_lower : p.d.fund ≤ p.H := by
  have hl : (1:ℝ) ≤ p.D.L := by exact_mod_cast p.hl
  exact le_mul_of_one_le_left p.d.fund_nn (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Schedule.coefficient_nonneg _ _)) (one_le_pow₀ hl))

theorem H_nn : 0 ≤ p.H := p.d.fund_nn.trans p.H_lower
theorem H_limit : p.limit ≤ p.H := by
  have hκ : 0 ≤ p.κ := zero_le_one.trans p.d.bound
  have hX : (p.L:ℝ) ≤ p.d.X := p.d.budget_le p.reached
  refine le_trans ?_ p.H_lower
  change 10^2000 * (p.L:ℝ)^200 * ((nnz p.A:ℝ)*p.κ + (p.k:ℝ)^3) ≤
    10^2000 * p.d.X^200 * ((nnz p.A:ℝ)*p.κ + (p.k:ℝ)^3)
  gcongr

theorem H_sparse : (nnz p.A:ℝ)*p.κ ≤ p.H :=
  (le_add_of_nonneg_right (by positivity)).trans (p.d.fund_lower.trans p.H_lower)

theorem fee_nn : 0 ≤ p.fee := p.plan.nonneg

theorem warm_bound (w : p.warm.Ω) (hw : p.warm.clear w) :
    ((p.raw p.warm (p.v p.T) w).cost:ℝ) ≤ 100 * p.B * p.H := by
  let D := p.D
  have hx : D.X 0 = p.A := ite_eq_left D.Tpos
  have hv : D.shift 0 0 = p.v p.T := by
    rw [D.zero_shift 0 (Nat.zero_le _),← p.terminal]
    simp [Trial.v,Trial.ρ,Schedule.rhoN,min_eq_left D.Rgt.le]
    rfl
  have h := p.plan.unscaled (p.boost.valid p.reached) w hw
  unfold Trial.raw at h
  rw [hx,hv] at h
  exact h


theorem extra (s : Edge p) (e : State n) (h : p.Safe e)
    (hraw : ∀ z, e.clear z → ((p.raw e s.v z).cost:ℝ) ≤ 100*p.B*p.H)
    (w : Inside e.Ω p.L n) : (s.ops e w:ℝ) ≤ (e.ops w.1.1:ℝ) + p.fee := by
  rw [Edge.ops,Nat.cast_add]
  apply add_le_add le_rfl
  split
  next hw =>
    have hb : (1:ℝ) ≤ p.B := by exact_mod_cast p.Bgt.le
    have hs : nnz (s.S e w.1) ≤ 2*nnz p.A := by
      rw [Edge.S,Schedule.join_nnz,two_mul]
      exact Nat.add_le_add (Saved.tall_nnz _ _ _) (Saved.tall_nnz _ _ _)
    have hr : ((p.raw e s.v w.1.1).cost:ℝ) ≤ 10100*(p.B:ℝ)^2*p.H := by
      have hH := p.H_nn
      refine (hraw _ hw).trans ?_
      have hB : (p.B:ℝ) ≤ (p.B:ℝ)^2 := by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 2)
      gcongr; norm_num
    exact (p.plan.pair p.A (s.S e w.1) (p.raw e s.v w.1.1) s.v (Real.sqrt s.v)
      w.1.2.1 w.2.1 le_rfl (by omega) hs s.high.positive (h.raw_valid s.high.positive _) hr).trans
      (le_add_of_nonneg_right (by positivity))
  next => simpa using p.fee_nn

theorem before_bound (w : p.before.Ω) :
    (p.before.ops w:ℝ) ≤ ((p.D.J:ℝ)+1+p.D.T+1) * p.fee := by
  rw [add_mul, one_mul]
  exact (p.extra p.initial p.warm p.warm_good.toSafe p.warm_bound w).trans
    (add_le_add (p.plan.down p.D.T le_rfl w.1.1) le_rfl)

theorem bit_bound {m : ℕ} (hm : m ≤ n) :
    p.H + bitCost p.L m ≤ p.fee := by
  have hN := p.hN
  have hl := p.hl
  have hn := p.positive
  have h : bitCost p.L m ≤ 30*p.L*nnz p.A := by
    unfold bitCost
    have ha := Nat.mul_le_mul_left p.L (hm.trans hN)
    have hb := Nat.le_mul_of_pos_left (nnz p.A) hl
    have hc := Nat.le_mul_of_pos_right p.L (hn.trans hN)
    nlinarith
  have ht := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at ht
  have hh : (nnz p.A:ℝ) ≤ p.H := p.plan.entries
  have hb : (1:ℝ) ≤ p.B := by exact_mod_cast p.Bgt.le
  have hl' : (1:ℝ) ≤ p.L := by exact_mod_cast hl
  have hH := p.H_nn
  have h1 : p.H ≤ (p.L:ℝ) * p.H := le_mul_of_one_le_left hH hl'
  have h2 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 30*(p.L:ℝ))
  have h3 : (p.L:ℝ) ≤ (p.L:ℝ)^3 := by simpa using pow_le_pow_right₀ hl' (by decide : 1 ≤ 3)
  refine le_trans (b := 31*(p.L:ℝ)*p.H) (by linarith only [h1,h2,ht]) ?_
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  change 31*(p.L:ℝ)*p.H ≤ 10^13*(p.L:ℝ)^3*(p.B:ℝ)^3*p.H
  apply mul_le_mul_of_nonneg_right _ hH
  exact (by gcongr; norm_num : 31*(p.L:ℝ) ≤ 10^13*(p.L:ℝ)^3).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))


theorem first_bound (w : p.first.Ω) :
    (p.first.ops w:ℝ) ≤ ((p.D.J:ℝ)+1+p.D.T+1+1) * p.fee := by
  rw [add_mul, one_mul]
  change ((p.before.ops w.1 + if p.before.clear w.1 then
    (p.boostAt p.before (p.v p.T) w).ops + bitCost p.L (width p.before w.1) else 0:ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  refine add_le_add (p.before_bound w.1) ?_
  split
  next hw =>
    rw [Nat.cast_add]
    exact (add_le_add (((p.boost_work w hw).2.trans p.setup_bound).trans p.H_limit) le_rfl).trans
      (p.bit_bound (select_le _))
  next => simpa using p.fee_nn

theorem ops_bound (r : ℕ) (hr : r ≤ p.T) (w : (p.run r).Ω) :
    ((p.run r).ops w:ℝ) ≤ ((p.D.J:ℝ)+1+p.D.T+1+1+r) * p.fee := by
  induction r with
  | zero => rw [Nat.cast_zero,add_zero]; exact p.first_bound w
  | succ r ih =>
    let s := p.edge (p.T - (r+1))
    let e := p.run r
    have h : r ≤ p.T := by omega
    have hh : ∀ z, e.clear z → ((p.raw e s.v z).cost:ℝ) ≤ 100*p.B*p.H := by
      intro z hz
      have ht := p.raw_work r h z hz s.high.positive
      refine (le_mul_of_one_le_left (by positivity) p.d.bound).trans (ht.trans ?_)
      exact mul_le_mul (by gcongr; norm_num) p.H_limit p.limit_nonneg (by positivity)
    rw [Nat.cast_succ,← add_assoc,add_mul,one_mul]
    exact (p.extra s e (p.run_good r h).toSafe hh w).trans (add_le_add (ih h w.1.1) le_rfl)

end Early.Params
end KE01.TracePower

