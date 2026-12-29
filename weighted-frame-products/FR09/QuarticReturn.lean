module
public import FR09.Quartic
public import FR09.Family
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.PadicValNat

/-! Applying the local theorem at a fixed quartic ratio along the sequence of cubic powers.
Arithmetic comparisons are stated separately, with no analytic inputs. -/
@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace FR09.Quartic

theorem order_tends_to_infinity :
    Tendsto (fun k : ℕ => (5^(3^k) : ℕ)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (5 : ℕ))).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))

/-- Any family of growing orders works provided the ratio stays fixed. -/
theorem eventually_solvable {L : ℝ} {g : V} {q : ℕ → ℕ}
    (hL : 0 < L) (hg : g.1^2+g.2^2=1) (hab : g.1*g.2 ≠ 0)
    (hq : Tendsto q atTop atTop) :
    ∀ᶠ k : ℕ in atTop, ∃ t : ℝ, ∃ x : Space,
      Real.sqrt (q k) * t^2 = 1 ∧ regularDomain t x ∧ system L (t,g) x = 0 := by
  obtain ⟨x,_,hx⟩ := local_solution hL hg hab
  let t := fun k => (Real.sqrt (Real.sqrt (q k)))⁻¹
  have ht : Tendsto t atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hq))).inv_tendsto_atTop
  have hp : Tendsto (fun k => (t k,g)) atTop (𝓝 (0,g)) :=
    ht.prodMk_nhds tendsto_const_nhds
  filter_upwards [hq.eventually (eventually_gt_atTop 0), hp.eventually hx] with k hk hs
  refine ⟨t k,x (t k,g),?_,hs⟩
  unfold t
  rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), mul_inv_cancel₀ (by positivity)]

theorem eventual_system {L : ℝ} {g : V}
    (hL : 0 < L) (hg : g.1^2+g.2^2=1) (hab : g.1*g.2 ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∃ t : ℝ, ∃ x : Space,
      Real.sqrt ((5^(3^k) : ℕ) : ℝ) * t^2 = 1 ∧
      regularDomain t x ∧ system L (t,g) x = 0 :=
  eventually_solvable hL hg hab order_tends_to_infinity

private theorem no_squares {n p : ℕ} (hp : Nat.Prime p) (hr : p % 4 = 3)
    (hd : p ∣ n) (hnd : ¬ p^2 ∣ n) : ¬ ∃ x y : ℕ, x^2 + y^2 = n := by
  have hn : n ≠ 0 := by rintro rfl; exact hnd (dvd_zero _)
  rintro ⟨x,y,he⟩
  have heven := Nat.eq_sq_add_sq_iff.mp ⟨x,y,he.symm⟩ p
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩) hr
  rw [Nat.even_iff, Nat.padicValNat_def, ← Nat.factorization_def n hp] at heven
  rw [hp.pow_dvd_iff_le_factorization hn] at hnd
  rw [hp.dvd_iff_one_le_factorization hn] at hd
  omega

/-- The residue of 125 modulo 252 is fixed by cubing. -/
theorem order_residue (k : ℕ) : 5^(3^(k+1)) ≡ 125 [MOD 252] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 3 (k+1), pow_mul]
    exact (ih.pow 3).trans (by decide)

theorem filters_of_residue {q : ℕ} (hr : q ≡ 125 [MOD 252]) :
    FR09.OutsideBasicFamilies (217*q) := by
  change q % 252 = 125 at hr
  have hd7 : 7 ∣ 217*q := by omega
  have hd3 : 3 ∣ 2*(217*q)-1 := by omega
  have hn7 : ¬ 7^2 ∣ 217*q := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hn3 : ¬ 3^2 ∣ 2*(217*q)-1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact ⟨by omega, by omega,
    no_pp (by decide : Nat.Prime 7) hd7 hn7 (by omega),
    no_pp (by decide : Nat.Prime 3) hd3 hn3 (by omega),
    no_power (by decide) hd3 hn3,
    no_squares (by decide) (by decide) hd7 hn7,
    no_squares (by decide) (by decide) hd3 hn3⟩

theorem eventual_filters :
    ∀ᶠ k : ℕ in atTop, FR09.OutsideBasicFamilies (217 * 5^(3^k)) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact filters_of_residue (order_residue l)

end FR09.Quartic
