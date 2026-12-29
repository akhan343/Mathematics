import TR05.Moments
import TR05.Cube
import TR05.RankTwo
import TR05.RankTwoGeneric

/-! The normalized probability conclusions. -/
noncomputable section
set_option autoImplicit false
open scoped ENNReal MeasureTheory
open MeasureTheory NLA.Statements.TR06 Filter
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}

/-- Positive finite mass, the absolute first moment, the strict tail and
the entire divergent range of positive moments under the same law. -/
def LowerBounds (n : Fin d → ℕ) (r : ℕ) : Prop :=
  InfiniteMean n r ∧ IsProbabilityMeasure (law n r) ∧
  (∫⁻ A, condition r A ∂law n r) = ⊤ ∧
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
    ENNReal.ofReal (c / T ^ (2/3 : ℝ)) ≤ law n r {A | ENNReal.ofReal T < condition r A}) ∧
  (∀ p : ℝ, 2/3 ≤ p → (∫⁻ A, condition r A ^ p ∂law n r) = ⊤)

theorem ThickTail.lowerBounds (h : ThickTail n r)
    (h₁ : 0 < Normalizer n r) (h₂ : Normalizer n r < ⊤) : LowerBounds n r := by
  have hu : numerator n r / Normalizer n r = ⊤ := by
    rw [h.diverges, ENNReal.top_div_of_lt_top h₂]
  exact ⟨⟨h₁,h₂,hu⟩, law_probability h₁ h₂, (law_mean n r).trans hu,
    h.survival h₁ h₂,fun _ hp => h.moments h₁ h₂ hp⟩

theorem cube_lowerBounds : LowerBounds Cube.dims 2 :=
  cube_thickTail.lowerBounds cube_infiniteMean_unconditional.1 cube_infiniteMean_unconditional.2.1

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

theorem PoleChart.lowerBounds {F : ℝ × Y → Tensor n ℝ} {y₀ : Y}
    (hp : PoleChart F r y₀) (hd : 0 < d) (hn : ∀ j, 0 < n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) : LowerBounds n r := by
  obtain ⟨h₁,h₂⟩ := normalizer_bounds hd hn hr hg
  exact (hp.thickTail hd hn hr hg).lowerBounds h₁ h₂

/-- No assumptions of uniqueness or smaller-format geometry are needed at
rank two. The generic complex uniqueness used here is itself proved. -/
theorem rankTwo_lowerBounds (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) :
    LowerBounds n 2 := by
  let q : Entry n := fun i => ⟨0,by have := hn i; omega⟩
  let j₀ : Fin d := ⟨0,by omega⟩
  exact (RankTwo.poleChart q j₀ hd hn).lowerBounds (by omega)
    (fun i => by have := hn i; omega) le_rfl (rankTwo_generic hd hn)

theorem rankTwo_infiniteMean (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) :
    InfiniteMean n 2 := (rankTwo_lowerBounds hd hn).1

/-- The general cancellation chart criterion. All lifts, the positive
measure of the chart, exceptional-set removal and integrals are proved.
Injectivity here is at a single explicitly parameterized limiting sum. -/
theorem Cubic.Data.lowerBounds (p : Cubic.Data n k Y) (y₀ : Y)
    (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hg : GenericComplexIdentifiable n (k+2))
    (hdim : Module.finrank ℝ (ℝ × Y) = ManifoldDimension n (k+2))
    (hi : Function.Injective (fderiv ℝ p.chart (0,y₀)))
    (ho : ∀ i, Outer (p.other i y₀) ≠ 0) : LowerBounds n (k+2) :=
  (p.poleChart y₀ hdim hi ho).lowerBounds (by omega) (fun j => by have := hn j; omega)
    (by omega) hg

end TR05
