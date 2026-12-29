module
public import FR09.Uniform
public import FR09.Bounded
import Mathlib.Tactic

/-! Sharp test at all sufficiently large quartic orders, with a single threshold
for all even seed sizes. -/
@[expose] public section
noncomputable section
open Matrix Filter
namespace FR09

theorem small_h :
    ∃ a : ℝ, 0 < a ∧ ∀ L h p D e δ : ℝ, 3 ≤ L → 0 < h → h < a → (L+2)*h^2 < 1 →
    0 < p → p ≤ 1 → |D| ≤ 1 → e^2 = 1 → h=p*δ → δ ≤ 2 → Reg.Sol L h p D e δ := by
  obtain ⟨C,hC⟩ := Reg.large
  obtain ⟨a,ha,hb⟩ := Reg.bounded C
  refine ⟨a,ha,?_⟩
  intro L h p D e δ hL hh hh' ht hp hp' hD he hd hd'
  rcases le_total C L with hl|hl
  · exact hC L h p D e δ hl hh ht hp hp' hD he hd
  · exact hb L h p D e δ hL hl hh hh' hp hp' hD he hd hd'

theorem uniform_quartic :
    ∃ Q : ℕ, ∀ q : ℕ, Q < q → IsPrimePow q → q%8 = 5 →
      ∀ N : ℕ, 2 < N → Even N → (HasPair q N ↔ N < q) := by
  obtain ⟨a,ha,hsol⟩ := small_h
  obtain ⟨Q,hQ⟩ := exists_nat_gt (a⁻¹ ^ 2)
  refine ⟨Q,?_⟩
  intro q hq hpq hr N hN heven
  constructor
  · rintro ⟨G,t,u,A,B,hg,hpair⟩
    have ho : Odd (Fintype.card G) := Nat.odd_iff.mpr (by omega)
    have := hpair.size_bound ho (by omega) (by omega)
    rw [Nat.even_iff] at heven
    omega
  intro hlt
  by_cases eq : q = N+1
  · exact edge_pair hpq heven hN eq
  obtain ⟨g,p,D,e,δ,hg,hp,hp',hD,he,hd,hd',hge,hgD⟩ := quartic_inputs hpq hr
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpos := Real.sqrt_pos.mpr hqr
  have hsmall : (Real.sqrt q)⁻¹ < a := by
    apply (inv_lt_comm₀ hpos ha).mpr
    apply (sq_lt_sq₀ (by positivity : 0 ≤ a⁻¹) hpos.le).mp
    rw [Real.sq_sqrt hqr.le]
    exact hQ.trans (by exact_mod_cast hq)
  have ht : ((N:ℝ)-1+2)*(Real.sqrt q)⁻¹^2 < 1 := by
    rw [inv_pow,Real.sq_sqrt hqr.le,← div_eq_mul_inv,div_lt_one hqr]
    have : (N:ℝ)+1 < q := by exact_mod_cast (show N+1 < q by omega)
    linarith
  have hL : (3:ℝ) ≤ (N:ℝ)-1 := by
    rw [Nat.even_iff] at heven
    have : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
    linarith
  exact hg.signed (mul_inv_cancel₀ hpos.ne') hp hd hge hgD
    (hsol _ _ _ _ _ _ hL (inv_pos.mpr hpos) hsmall ht hp hp' hD he hd hd')

theorem uniform_product :
    ∃ Q : ℕ, ∀ q : ℕ, Q < q → IsPrimePow q → q%8 = 5 →
      ∀ m : ℕ, 2 ≤ m → IsPrimePow (2*m-1) → 2*m < q → ExistsETF (m*q) := by
  obtain ⟨Q,hQ⟩ := uniform_quartic
  refine ⟨Q,?_⟩
  intro q hq hp hr m hm hmp hlt
  obtain ⟨ι,t,u,X,M,hc,hX,hrv⟩ := paley_seed hm hmp
  exact ((hQ q hq hp hr (2*m) (by omega) (even_two_mul m)).mpr hlt).multiply
    hc (by omega) hX hrv (by omega)

end FR09
