module

public import Transfer.LowerBridge
public import SharpLimits.Main
public import KhanSieve.Main
public import Connections.SmallBudgets
public import MF25.Witness

/-!
# Sharp bounds for the real same-degree maximum

The source of the estimates is the Lean development of Minrui Xu and
Zemao Wang, revision fe18309ba63388af480aa1ebd3190139ce9bdd05.
This file transfers the estimates across the equalities in LowerBridge.
The deficit is always formed in ℝ. The set to be approximated has its
leading coefficient nonzero in every degree, including degree zero.
-/

@[expose] public noncomputable section
namespace MF25
open Filter Topology Asymptotics MultiplicationBudget

/-- The largest degree for which no nonzero rational equation vanishes
on every same-degree output. This is a second, potentially larger maximum. -/
def algebraicD (m : ℕ) : ℕ := sSup {r | ¬ Obstruction m r}

theorem algebraicD_eq_XuWang : algebraicD = AlgebraicBoundary.D := by
  funext m
  unfold algebraicD AlgebraicBoundary.D
  simp only [obstruction_iff_not_noIdentity, not_not]

theorem algebraicD_maximum (m : ℕ) :
    IsGreatest {r | ¬ Obstruction m r} (algebraicD m) := by
  simp only [obstruction_iff_not_noIdentity, not_not, algebraicD_eq_XuWang]
  exact AlgebraicBoundary.D_greatest m

theorem d_le_algebraicD (m : ℕ) : d m ≤ algebraicD m := by
  rw [d_eq_XuWang,algebraicD_eq_XuWang]
  exact AlgebraicBoundary.d_le_D m

/-- A sharp obstruction, uniformly over all sufficiently large budgets
and all output degrees at or above the displayed threshold. -/
theorem sharp_obstruction {c : ℝ} (hc : c < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (m:ℝ)^2 - c*(m:ℝ)^2 / Real.logb 2 (m:ℝ) ≤ r → Obstruction m r := by
  filter_upwards [SharpLimits.sharp_obstruction hc] with m h
  exact fun r hr => (obstruction_iff_not_noIdentity m r).mpr (h r hr)

theorem sharp_limit :
    Tendsto (fun m : ℕ => ((m:ℝ)^2 - (d m:ℝ)) * Real.logb 2 (m:ℝ) / (m:ℝ)^2)
      atTop (𝓝 1) := by
  rw [d_eq_XuWang]
  exact SharpLimits.real_limit

theorem sharp_equivalent :
    (fun m : ℕ => (m:ℝ)^2 - (d m:ℝ)) ~[atTop]
      (fun m : ℕ => (m:ℝ)^2 / Real.logb 2 (m:ℝ)) := by
  rw [d_eq_XuWang]
  exact SharpLimits.equivalent (fun _ => le_rfl) AlgebraicBoundary.d_le_D

theorem algebraic_equivalent :
    (fun m : ℕ => (m:ℝ)^2 - (algebraicD m:ℝ)) ~[atTop]
      (fun m : ℕ => (m:ℝ)^2 / Real.logb 2 (m:ℝ)) := by
  rw [algebraicD_eq_XuWang]
  exact SharpLimits.equivalent AlgebraicBoundary.d_le_D (fun _ => le_rfl)

/-- The sharp asymptotic does not identify the two maxima at fixed m. -/
theorem algebraic_gap_small :
    (fun m : ℕ => (algebraicD m:ℝ) - (d m:ℝ)) =o[atTop]
      (fun m : ℕ => (m:ℝ)^2 / Real.logb 2 (m:ℝ)) := by
  rw [d_eq_XuWang,algebraicD_eq_XuWang]
  have h : (fun m : ℕ => (AlgebraicBoundary.D m:ℝ) - (AlgebraicBoundary.d m:ℝ)) =
      (fun m => (AlgebraicBoundary.gap m:ℝ)) := by
    funext m
    exact (Nat.cast_sub (AlgebraicBoundary.d_le_D m)).symm
  rw [h]
  exact SharpLimits.gap_small

theorem equation_ten {m r : ℕ} (hm : 10 ≤ m) (hr : m*(m-1) ≤ r) : Obstruction m r := by
  unfold Obstruction
  rw [chart_eq]
  exact KhanSieve.rational_obstruction hm hr

theorem upper_ten {m : ℕ} (hm : 10 ≤ m) : d m < m*(m-1) := by
  rw [d_eq_XuWang]
  exact KhanSieve.real_lt hm

theorem algebraic_upper_ten {m : ℕ} (hm : 10 ≤ m) : algebraicD m < m*(m-1) := by
  rw [algebraicD_eq_XuWang]
  exact KhanSieve.algebraic_lt hm

/-- An equation survives passage to the same-degree Euclidean closure. -/
theorem Obstruction.closed {m r : ℕ} (h : Obstruction m r) :
    ∃ q : RationalRelation r, q ≠ 0 ∧
      ∀ v ∈ closure (outputs m r), MvPolynomial.aeval v q = 0 := by
  obtain ⟨q,hn,van⟩ := h
  let P := MvPolynomial.map (algebraMap ℚ ℝ) q
  have sub : closure (outputs m r) ⊆ {y | MvPolynomial.eval y P = 0} := by
    apply closure_minimal _ (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    intro y hy
    exact (convert_eval y q).trans (van y hy)
  exact ⟨q,hn,fun y hy => (convert_eval y q).symm.trans (sub hy)⟩

/-- Use the companion construction of an explicit algebraically independent
coefficient vector. Distances are measured in the Euclidean norm. -/
theorem Obstruction.separated {m r : ℕ} (h : Obstruction m r) :
    witness r (Fin.last r) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ outputs m r,
      ε ≤ dist ((euclidean r).symm (witness r)) ((euclidean r).symm y) := by
  obtain ⟨q,hn,van⟩ := h.closed
  refine ⟨(independent r).ne_zero _,?_⟩
  by_contra! near
  have sub : (euclidean r).symm (witness r) ∈ closure ((euclidean r).symm '' outputs m r) := by
    apply Metric.mem_closure_iff.mpr
    intro ε pos
    obtain ⟨y,hy,lt⟩ := near ε pos
    exact ⟨_,⟨y,hy,rfl⟩,lt⟩
  have hit : witness r ∈ closure (outputs m r) := by
    simpa [Set.image_image,Function.comp_def] using
      image_closure_subset_closure_image (euclidean r).continuous (Set.mem_image_of_mem _ sub)
  exact hn (algebraicIndependent_iff.mp (independent r) q (van _ hit))

theorem ten_separation {m r : ℕ} (hm : 10 ≤ m) (hr : m*(m-1) ≤ r) :
    witness r (Fin.last r) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ outputs m r,
      ε ≤ dist ((euclidean r).symm (witness r)) ((euclidean r).symm y) :=
  (equation_ten hm hr).separated

theorem sharp_separation {c : ℝ} (hc : c < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (m:ℝ)^2 - c*(m:ℝ)^2 / Real.logb 2 (m:ℝ) ≤ r →
      witness r (Fin.last r) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ outputs m r,
        ε ≤ dist ((euclidean r).symm (witness r)) ((euclidean r).symm y) := by
  filter_upwards [sharp_obstruction hc] with m h
  exact fun r hr => (h r hr).separated

theorem first_six_values :
    d 0 = 1 ∧ d 1 = 2 ∧ d 2 = 4 ∧ d 3 = 8 ∧ d 4 = 12 ∧ d 5 = 20 := by
  rw [d_eq_XuWang]
  exact ⟨AlgebraicBoundary.zero_gate.1, AlgebraicBoundary.one_gate.1,
    AlgebraicBoundary.two_gates.1, AlgebraicBoundary.three_gates.1,
    AlgebraicBoundary.four_gates.1, OneHole.d_five⟩

theorem six_values : (d 6 = 30 ∨ d 6 = 32) ∧ algebraicD 6 = 32 := by
  rw [d_eq_XuWang,algebraicD_eq_XuWang,AlgebraicBoundary.d_six]
  exact ⟨dSix_eq_thirty_or_thirty_two, AlgebraicBoundary.D_six⟩

theorem six_iff : d 6 = 32 ↔ Covered 6 32 := by
  rw [d_eq_XuWang,covered_iff_denseAt,AlgebraicBoundary.d_six,AlgebraicBoundary.dense_six_iff]
  exact dSix_eq_thirty_two_iff

#print axioms MF25.sharp_obstruction
#print axioms MF25.sharp_limit
#print axioms MF25.sharp_equivalent
#print axioms MF25.algebraic_equivalent
#print axioms MF25.algebraic_gap_small
#print axioms MF25.equation_ten
#print axioms MF25.upper_ten
#print axioms MF25.algebraic_upper_ten
#print axioms MF25.ten_separation
#print axioms MF25.sharp_separation
#print axioms MF25.first_six_values
#print axioms MF25.six_values
#print axioms MF25.six_iff
end MF25
