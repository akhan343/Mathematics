module
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
public import TauCeti.Algebra.Polynomial.Eval.Infinity
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Tactic

@[expose] public section
open Polynomial SignType Filter Finset TauCeti.SignDetermination
open scoped Matrix
namespace MF25.QE

/-!
A finite sign test for univariate existential formulas. The two outer
samples are represented by the signs at infinity. Tarski queries at
roots of the product and of its derivative supply the other samples.
-/

namespace Line
variable {n : ℕ}

/-- One coefficient of the sign vector at the left end of ℝ. -/
def left (a : ℕ × SignType) : SignType := a.2 * (-1)^a.1

noncomputable def heads (Q : Fin n → ℝ[X]) (i : Fin n) : ℕ × SignType :=
  ((Q i).natDegree, sign (Q i).leadingCoeff)

/-- Evaluate the truth table on all root sign vectors with positive counts. -/
def anyRoot (g : (Fin n → SignType) → Bool) (query : (Fin n → Fin 3) → ℤ) : Bool :=
  decide (∃ s : Fin n → SignType, g s = true ∧
    0 < (fullInverse (Fin n) *ᵥ fun e => (query e:ℚ)) s)

theorem anyRoot_iff (g : (Fin n → SignType) → Bool) (p : ℝ[X]) (Q : Fin n → ℝ[X]) :
    anyRoot g (fun e => p.tarskiQuery (∏ j, Q j ^ (e j).val)) = true ↔
      ∃ x ∈ p.roots.toFinset, g (fun i => sign ((Q i).eval x)) = true := by
  simp only [anyRoot,decide_eq_true_eq,fullInverse_mulVec_tarskiQuery,Nat.cast_pos,signCount_pos]
  constructor
  · rintro ⟨s,hs,x,hx,he⟩
    exact ⟨x,hx,(funext he).symm ▸ hs⟩
  · rintro ⟨x,hx,hg⟩
    exact ⟨_,hg,x,hx,fun _ => rfl⟩

private theorem tailLeft (Q : Fin n → ℝ[X]) :
    ∀ᶠ x : ℝ in atBot, (fun i => sign ((Q i).eval x)) = (fun i => left (heads Q i)) := by
  simp only [funext_iff,eventually_all]
  intro i
  obtain ⟨B,hB⟩ := (Q i).exists_sign_atBot
  filter_upwards [eventually_lt_atBot B] with x hx
  simpa [left,heads,sign_mul,sign_pow] using hB x hx

private theorem tailRight (Q : Fin n → ℝ[X]) :
    ∀ᶠ x : ℝ in atTop, (fun i => sign ((Q i).eval x)) = (fun i => (heads Q i).2) := by
  simp only [funext_iff,eventually_all]
  intro i
  obtain ⟨B,hB⟩ := (Q i).exists_sign_atTop
  exact (eventually_gt_atTop B).mono hB

private noncomputable def bound (p : ℝ[X]) : ℝ := (∑ x ∈ p.roots.toFinset, |x|) + 1

private theorem root_between (Q : Fin n → ℝ[X]) (i : Fin n) (z : ℝ) (hi : Q i ≠ 0)
    (hz : (Q i).eval z = 0) :
    -bound (sampleProduct Q) < z ∧ z < bound (sampleProduct Q) := by
  have h : z ∈ (sampleProduct Q).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots (sampleProduct_ne_zero Q)]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hi) hz
  have hs : |z| ≤ ∑ x ∈ (sampleProduct Q).roots.toFinset, |x| :=
    single_le_sum (fun x _ => abs_nonneg x) h
  unfold bound
  constructor <;> linarith [neg_abs_le z,le_abs_self z]

private theorem outerLeft (Q : Fin n → ℝ[X]) :
    (fun i => sign ((Q i).eval (-bound (sampleProduct Q)))) =
      (fun i => left (heads Q i)) := by
  obtain ⟨x,hx,he⟩ := ((eventually_le_atBot (-bound (sampleProduct Q))).and
    (tailLeft Q)).exists
  rw [← he]
  funext i
  by_cases hi : Q i = 0
  · simp [hi]
  exact ((Q i).sign_eval_const hx fun z hz h => (root_between Q i z hi h).1.not_ge hz.2).symm

private theorem outerRight (Q : Fin n → ℝ[X]) :
    (fun i => sign ((Q i).eval (bound (sampleProduct Q)))) =
      (fun i => (heads Q i).2) := by
  obtain ⟨x,hx,he⟩ := ((eventually_ge_atTop (bound (sampleProduct Q))).and
    (tailRight Q)).exists
  rw [← he]
  funext i
  by_cases hi : Q i = 0
  · simp [hi]
  exact (Q i).sign_eval_const hx fun z hz h => (root_between Q i z hi h).2.not_ge hz.1

theorem wholeLine (Q : Fin n → ℝ[X]) (g : (Fin n → SignType) → Bool) :
    (g (fun i => left (heads Q i)) = true ∨ g (fun i => (heads Q i).2) = true ∨
    (∃ x ∈ (sampleProduct Q).roots.toFinset, g (fun i => sign ((Q i).eval x)) = true) ∨
    (∃ x ∈ (sampleProduct Q).derivative.roots.toFinset,
      g (fun i => sign ((Q i).eval x)) = true)) ↔
    ∃ x : ℝ, g (fun i => sign ((Q i).eval x)) = true := by
  rw [← outerLeft Q,← outerRight Q]
  constructor
  · rintro (h|h|⟨x,_,h⟩|⟨x,_,h⟩) <;> exact ⟨_,h⟩
  · rintro ⟨x,h⟩
    obtain ⟨y,hy,he⟩ := exists_mem_signSamples_sign_eq Q x
    have h' : g (fun i => sign ((Q i).eval y)) = true := by rw [funext he]; exact h
    rcases (mem_signSamples _ _).mp hy with hr|hr|heq|heq
    · exact Or.inr (Or.inr (Or.inl ⟨y,hr,h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨y,hr,h'⟩))
    · subst y; exact Or.inl h'
    · subst y; exact Or.inr (Or.inl h')

end Line
end MF25.QE
