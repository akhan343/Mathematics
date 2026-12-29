module
public import FR09.Words
public import FR09.Five
public import FR09.Character
public import FR09.Wave
public import FR09.QuarticReturn
public import FR09.Product
public import FR09.Family
import Mathlib.Tactic.NormNum.Prime

/-! A second infinite series. The starting index is existential. -/
@[expose] public section
noncomputable section
open Matrix Filter FR09.Quartic
namespace FR09

theorem QS.Available.apply_system {n m : ℕ} {g : ℂ} (ha : QS.Available n g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X M : Matrix ι ι ℂ}
    (hc : Fintype.card ι = 2*m) (hm : 0 < m) (hX : Conference X) (hr : Reverses X M)
    {t : ℝ} {x : Space} (ht : Real.sqrt (n : ℝ) * t^2 = 1)
    (hd : regularDomain t x) (hs : system (Fintype.card ι-1 : ℝ) (t,QS.coord g) x = 0) :
    ExistsETF (m*n) := by
  obtain ⟨G,a,b,c,K,f,h,r,hn,model⟩ := ha
  have he : Real.sqrt (n : ℝ) = r := by
    rw [← hn, ← model.size, Real.sqrt_sq model.pos.le]
  rw [he] at ht
  have hp := model.make_pair (N := Fintype.card ι) ht hd hs
  have hn' : 0 < n := by
    rw [← hn]
    exact Fintype.card_pos
  exact (product_conference hX hr hp).existsETF (Nat.mul_pos hm hn')
    (by rw [Fintype.card_prod,hc,hn,Nat.mul_assoc])

/-- A fixed reversing seed works along any diverging sequence of
orders with the same nondegenerate Fourier phase. -/
theorem quartic_multiply {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X M : Matrix ι ι ℂ} (hc : Fintype.card ι = 2*m) (hm : 0 < m)
    (hX : Conference X) (hr : Reverses X M) {g : ℂ} (hu : ‖g‖ = 1)
    (hg : g.re * g.im ≠ 0) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (ha : ∀ k, QS.Available (n k) g) :
    ∀ᶠ k : ℕ in atTop, ExistsETF (m * n k) := by
  have hl : 0 < (Fintype.card ι - 1 : ℝ) := sub_pos.mpr
    (by exact_mod_cast (show 1 < Fintype.card ι by omega))
  filter_upwards [eventually_solvable hl (QS.coord_norm hu) hg hn] with k hk
  obtain ⟨t,x,ht,hd,hs⟩ := hk
  exact (ha k).apply_system hc hm hX hr ht hd hs

theorem powers_of_five {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X M : Matrix ι ι ℂ} (hc : Fintype.card ι = 2*m) (hm : 0 < m)
    (hX : Conference X) (hr : Reverses X M) :
    ∀ᶠ k : ℕ in atTop, ExistsETF (m * 5^(3^k)) := by
  obtain ⟨g,hu,hg,ha⟩ := QS.available_five
  exact quartic_multiply hc hm hX hr hu hg order_tends_to_infinity ha.iterate_cube

theorem quartic_etf {m : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1)) :
    ∀ᶠ k : ℕ in atTop, ExistsETF (m * 5^(3^k)) := by
  obtain ⟨ι,a,b,X,M,hc,hX,hr⟩ := paley_seed hm hp
  exact powers_of_five hc (by omega) hX hr

theorem quartic_217 :
    ∀ᶠ k : ℕ in atTop, ExistsETF (217 * 5^(3^k)) ∧ OutsideBasicFamilies (217 * 5^(3^k)) :=
  (quartic_etf (by decide : 2 ≤ 217) (show Nat.Prime 433 by norm_num).isPrimePow).and
    eventual_filters

theorem odd_powers {m b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X M : Matrix ι ι ℂ} (hc : Fintype.card ι = 2*m) (hm : 0 < m)
    (hX : Conference X) (hr : Reverses X M)
    {g : ℂ} (hu : ‖g‖ = 1) (hg : g.re * g.im ≠ 0)
    (hb : 1 < b) (hs : QS.Available b g) :
    ∀ᶠ k : ℕ in atTop, ExistsETF (m * b^(2*k+1)) := by
  have ht : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun k h => by omega
  exact quartic_multiply hc hm hX hr hu hg
    ((tendsto_pow_atTop_atTop_of_one_lt hb).comp ht) hs.odd_power

theorem odd_five_etf {m : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1)) :
    ∀ᶠ k : ℕ in atTop, ExistsETF (m * 5^(2*k+1)) := by
  obtain ⟨ι,a,b,X,M,hc,hX,hr⟩ := paley_seed hm hp
  obtain ⟨g,hu,hg,ha⟩ := QS.available_five
  exact odd_powers hc (by omega) hX hr hu hg (by decide : 1 < 5) ha

theorem odd_quartic_etf {m b : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1))
    (hb : IsPrimePow b) (hr : b % 8 = 5) :
    ∀ᶠ k : ℕ in atTop, ExistsETF (m * b^(2*k+1)) := by
  obtain ⟨ι,a,c,X,M,hc,hX,hM⟩ := paley_seed hm hp
  obtain ⟨g,hu,hg,ha⟩ := QS.available_quartic hb hr
  exact odd_powers hc (by omega) hX hM hu hg (by omega : 1 < b) ha

end FR09
