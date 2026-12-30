import KE01.EarlyFilter
import KE01.Metered

/-! Cost of the second chain on every history. Only observed resource
tests guard the expensive work. No approximation event enters the bounds. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Early.Params
open Power Switch Stack Recursive
variable {n : ℕ} (p : Params n)

theorem top_slots (w : p.before.Ω) (hw : p.before.clear w) :
    ((1 + width p.before w + selected (p.before.U.col.z w) +
      nnz (p.before.U.core p.A w) : ℕ):ℝ) ≤ p.topCap := by
  let V : Layer p.before.Ω n := earlier p.warm.U p.L
  have ht : edgeWork p.before.U V p.A p.A w ≤ p.topCap := hw.2
  rw [← edgeSlots_cast] at ht
  refine le_trans (Nat.cast_le.mpr ?_) ht
  unfold width edgeSlots
  omega

theorem boost_work (w : p.first.Ω) (hw : p.first.clear w) :
    (((p.first.f w).cost:ℝ) + nnz (p.first.U.core p.A w)) ≤ p.quota 0 ∧
    ((p.boostAt p.before (p.v p.T) w).ops:ℝ) ≤ (p.k:ℝ) * p.quota 0 := by
  have hs := p.top_slots w.1 hw
  let N := 1 + width p.before w.1 + selected (p.before.U.col.z w.1) +
    nnz (p.before.U.core p.A w.1)
  let f := PowerApply.factor p.L
  have hf : 1 ≤ f := Nat.mul_pos (by decide) (pow_pos p.hl _)
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hq : p.quota 0 = 4*(f:ℝ)*(p.topCap+(p.k:ℝ)^2) := by
    rw [quota]
    unfold f PowerApply.factor
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have ha := (PowerApply.boosted_work (p.before.U.core p.A w.1)
    (Pad.pad (width p.before w.1) w.2) (p.shift p.T) p.d.hk ((select_le _).trans p.dim) p.hL).2
  have h1 : ((p.first.f w).cost:ℝ) ≤ (f:ℝ)*((N:ℝ)+(p.k:ℝ)^2) := by
    rw [← Nat.cast_pow,← Nat.cast_add,← Nat.cast_mul]
    exact Nat.cast_le.mpr ha.1
  have h2 : ((p.boostAt p.before (p.v p.T) w).ops:ℝ) ≤
      (f:ℝ)*p.k*((N:ℝ)+(p.k:ℝ)^2) := by
    rw [← Nat.cast_pow,← Nat.cast_add,← Nat.cast_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr ha.2
  have hn : (nnz (p.first.U.core p.A w):ℝ) ≤ N :=
    Nat.cast_le.mpr (Nat.le_add_left _ _)
  have he : (N:ℝ) ≤ p.topCap := hs
  have h0 : 0 ≤ p.topCap := (Nat.cast_nonneg _).trans he
  have hm : (N:ℝ) ≤ (f:ℝ)*((N:ℝ)+(p.k:ℝ)^2) :=
    (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) hf')
  have ht : (f:ℝ)*((N:ℝ)+(p.k:ℝ)^2) ≤ (f:ℝ)*(p.topCap+(p.k:ℝ)^2) := by gcongr
  rw [hq]
  constructor
  · linarith only [h1,hn,hm,ht,Nat.cast_nonneg (α:=ℝ) N]
  · rw [mul_right_comm,mul_comm _ (p.k:ℝ)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [hm,ht,Nat.cast_nonneg (α:=ℝ) N]


theorem budget_run (r : ℕ) (hr : r ≤ p.T) (w : (p.run r).Ω) (hw : (p.run r).clear w) :
    (((p.run r).f w).cost:ℝ) + nnz ((p.run r).U.core p.A w) ≤ p.quota r := by
  induction r with
  | zero => exact (p.boost_work w hw).1
  | succ r ih =>
    let i := p.T - (r+1)
    let s := p.edge i
    let e := p.run r
    let z : Inside e.Ω p.L n := w
    let U := s.U e
    let V := earlier e.U p.L
    let W := edgeSlots U V p.A p.A z
    have hW : (W:ℝ) ≤ p.cap i := (edgeSlots_cast U V p.A p.A z).le.trans hw.2
    have hC : nnz (U.core p.A z) ≤ W := by unfold W edgeSlots; omega
    have hd : footprint (U.core p.A z) (packedCore V.row U.col p.A z) ≤ W := by
      unfold W footprint edgeSlots
      omega
    have he := descend_work (q := e.f z.1.1) hd (le_refl (nnz (e.U.core p.A z.1.1)))
      s.scale.positive s.le p.hl p.base
    rw [show s.v/s.u = p.γ i from (div_eq_iff s.scale.positive.ne').mpr s.next.symm] at he
    have hs := ih (by omega) z.1.1 hw.1
    refine (add_le_add le_rfl (Nat.cast_le.mpr hC)).trans (he.trans ?_)
    rw [quota]
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_comm (p.cap _)]
    exact add_le_add hs hW

theorem raw_work (r : ℕ) (hr : r ≤ p.T) (w : (p.run r).Ω) (hw : (p.run r).clear w)
    {v : ℝ} (hv : 0 < v) :
    p.κ * ((p.raw (p.run r) v w).cost:ℝ) ≤ 7 * p.B * p.limit := by
  let e := p.run r
  have hn := p.hN
  have h1 := p.hn
  have hh := e.U.row.short_nnz p.A w
  have hl := select_le (e.U.row.z w)
  have hd : footprint p.A (e.U.row.short p.A w) ≤ 6 * nnz p.A := by unfold footprint; omega
  have he := descend_work (q := e.f w) hd (le_refl (nnz (e.U.core p.A w))) hv le_rfl p.hl p.base
  rw [div_self hv.ne',Real.sqrt_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at he
  have hκ : 0 ≤ p.κ := zero_le_one.trans p.d.bound
  have ht : (nnz p.A:ℝ) * p.κ ≤ p.limit := by
    have hk : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ hk)))
  have ha := (mul_le_mul_of_nonneg_left (p.budget_run r hr w hw) hκ).trans (p.quota_bound r hr)
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans he) hκ).trans ?_
  rw [mul_left_comm,show 7 * (p.B:ℝ) * p.limit = p.B * (7 * p.limit) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold e
  linarith only [ha,ht]

end KE01.TracePower.Early.Params

