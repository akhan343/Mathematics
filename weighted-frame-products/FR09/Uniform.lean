module
public import FR09.Character
public import FR09.SignedWave
public import FR09.Large
public import FR09.Endpoint
public import FR09.Limit
import Mathlib.Tactic

/-! An absolute threshold for the quartic multiplier. -/
@[expose] public section
noncomputable section
open Matrix Filter
namespace FR09

/-- Integrality of the real part alone controls the imaginary part. -/
theorem gap_of_integral {q : ℕ} {g : ℂ} (hu : ‖g‖ = 1)
    (hne : g.re*g.im ≠ 0) (hq : 0 < q)
    {z : ℤ} (hz : ((Real.sqrt q : ℂ)*g^2).re = z) :
    1 ≤ 2 * Real.sqrt q * |g.re*g.im| := by
  have hg := QS.coord_norm hu
  simp only [QS.coord] at hg
  rw [Complex.re_ofReal_mul,sq,Complex.mul_re] at hz
  have hp : 0 < Real.sqrt (q:ℝ) := by positivity
  have ha : 0 < 2 * Real.sqrt q * |g.re*g.im| :=
    mul_pos (by positivity) (abs_pos.mpr hne)
  have he : (2 * Real.sqrt q * |g.re*g.im|)^2 + (z : ℝ)^2 = (q:ℝ) := by
    rw [← hz, mul_pow, sq_abs]
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    linear_combination (q:ℝ)*(g.re^2+g.im^2+1)*hg
  have hzq : (z:ℝ)^2 < q := by nlinarith
  have hzq' : z^2 < (q : ℤ) := by exact_mod_cast hzq
  have hz1 : (z:ℝ)^2 + 1 ≤ q := by exact_mod_cast (show z^2+1 ≤ (q:ℤ) by omega)
  nlinarith

def HasPair (q N : ℕ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (A B : Matrix G G ℂ),
    Fintype.card G = q ∧ PhasePair A B N

theorem quartic_inputs {q : ℕ} (hq : IsPrimePow q) (hr : q%8 = 5) :
    ∃ (g : ℂ) (p D e δ : ℝ), QS.Available q g ∧
      0 < p ∧ p ≤ 1 ∧ |D| ≤ 1 ∧ e^2 = 1 ∧ (Real.sqrt q)⁻¹ = p*δ ∧
      δ ≤ 2 ∧ g.re*g.im = e*p ∧ D = g.re^2-g.im^2 := by
  obtain ⟨g,hu,hne,⟨z,hz⟩,ha⟩ := QS.available_integral hq hr
  have hq' : 0 < q := by omega
  have hn := gap_of_integral hu hne hq' hz
  have hg := QS.coord_norm hu
  simp only [QS.coord] at hg
  let p := |g.re*g.im|
  have hp : 0 < p := abs_pos.mpr hne
  refine ⟨g,p,g.re^2-g.im^2,(g.re*g.im)/p,(Real.sqrt q)⁻¹/p,ha,hp,?_,?_,?_,
    (mul_div_cancel₀ _ hp.ne').symm,?_,(div_mul_cancel₀ _ hp.ne').symm,rfl⟩
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (g.re+g.im),sq_nonneg (g.re-g.im)]
  · apply abs_le.mpr
    constructor <;> nlinarith
  · unfold p; rw [div_pow,sq_abs,div_self (by positivity)]
  · rw [div_le_iff₀ hp, inv_eq_one_div, div_le_iff₀ (by positivity : 0 < Real.sqrt (q:ℝ))]
    unfold p
    linarith

theorem HasPair.multiply {q m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X M : Matrix ι ι ℂ} (hc : Fintype.card ι = 2*m) (hm : 0 < m)
    (hX : Conference X) (hr : Reverses X M) (hq : 0 < q)
    (ha : HasPair q (2*m)) : ExistsETF (m*q) := by
  obtain ⟨G,t,u,A,B,hg,hp⟩ := ha
  rw [← hc] at hp
  apply (product_conference hX hr hp).existsETF (Nat.mul_pos hm hq)
  rw [Fintype.card_prod,hg,hc,Nat.mul_assoc]

theorem edge_pair {q N : ℕ} (hq : IsPrimePow q) (he : Even N) (hn : 2 < N)
    (hh : q = N+1) : HasPair q N := by
  obtain ⟨m,rfl⟩ := he
  have hpp : IsPrimePow (2*(m+1)-1) := by rwa [show 2*(m+1)-1 = q by omega]
  obtain ⟨Z,hZ⟩ := (existsETF_iff (d := m+1) (by omega)).mp (paley_etf (by omega) hpp)
  have hc : Fintype.card (Option (Fin q)) = 2*(m+1) := by
    rw [Fintype.card_option,Fintype.card_fin]; omega
  have hp := (hZ.relabel (Fintype.equivFinOfCardEq hc)).endpoint_pair
    (N := m+m) (by rw [Fintype.card_fin,hh])
  exact ⟨Fin q,inferInstance,inferInstance,_,_,Fintype.card_fin q,hp⟩

end FR09
