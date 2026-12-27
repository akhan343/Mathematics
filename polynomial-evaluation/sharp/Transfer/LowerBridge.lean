module

public import MF25.Main
public import MatrixCertificates.DegreeSixAlgebraic

/-!
# Relating the two exact-degree models

Xu and Wang's multiplicative-budget development, revision
fe18309ba63388af480aa1ebd3190139ce9bdd05, describes a computation by
its suffix. MF25 describes the prefix. Neither description bounds the
degree along that computation. This module extends the earlier six-gate
bridge to all budgets, including degree-zero outputs.
-/

@[expose] public section

namespace MF25
open Polynomial MultiplicationBudget

namespace Transfer

variable {K : Type} [Field K] {V : MF25.Space K} {m n : ℕ} {p : K[X]}

theorem inputs_eq (K : Type) [Field K] : initial K = inputs K := by
  rw [initial, inputs, ← Submodule.span_union]
  congr 1

/-- Move a completed prefix back to the front of the suffix. -/
theorem prepend (h : Reach m V) (q : Computes V n p) :
    Computes (inputs K) (m+n) p := by
  induction h generalizing n with
  | start => rw [zero_add, ← inputs_eq]; exact q
  | step base hf hg ih =>
    rw [Nat.succ_add, ← Nat.add_succ]
    exact ih (.gate hf hg q)

/-- Execute the remaining suffix starting with a reached subspace. -/
theorem append (q : Computes V n p) (h : Reach m V) :
    ∃ W, Reach (m+n) W ∧ p ∈ W := by
  induction q generalizing m with
  | finish hp => exact ⟨_,h,hp⟩
  | gate hf hg _ ih =>
    rw [Nat.add_succ, ← Nat.succ_add]
    exact ih (h.step hf hg)

theorem fixed_iff :
    (∃ W, Reach n W ∧ p ∈ W) ↔ Computes (inputs K) n p := by
  constructor
  · rintro ⟨W, hw, hp⟩
    exact prepend hw (.finish hp)
  · intro q
    have h : Reach 0 (inputs K) := inputs_eq K ▸ Reach.start
    simpa using append q h

theorem can_iff : Can m p ↔ ∃ n ≤ m, Computes (inputs K) n p := by
  unfold Can
  simp only [fixed_iff]

end Transfer

/-- The nonzero leading coefficient in the exact-output model excludes
the zero polynomial even for r = 0, where natural degree alone cannot. -/
theorem chart_eq (m r : ℕ) :
    MF25.outputs m r = AlgebraicBoundary.exactOutputs m r := by
  ext v
  constructor
  · rintro ⟨p,h,deg,eq⟩
    obtain ⟨n,le,q⟩ := Transfer.can_iff.mp h
    refine ⟨?_, p,n,le,q,natDegree_eq_of_degree_eq_some deg,fun i => (eq i).symm⟩
    rw [← eq (Fin.last r)]
    exact coeff_ne_zero_of_eq_degree deg
  · rintro ⟨hv,p,n,le,q,deg,eq⟩
    have nz : p ≠ 0 := by
      rintro rfl
      exact hv ((eq (Fin.last r)).trans (coeff_zero _))
    exact ⟨p,Transfer.can_iff.mpr ⟨n,le,q⟩,by rw [degree_eq_natDegree nz,deg],
      fun i => (eq i).symm⟩

theorem covered_iff_denseAt (m r : ℕ) :
    Covered m r ↔ AlgebraicBoundary.DenseAt m r := by
  unfold Covered AlgebraicBoundary.DenseAt
  rw [chart_eq]

theorem d_eq_XuWang : MF25.d = AlgebraicBoundary.d := by
  funext m
  unfold d AlgebraicBoundary.d
  simp only [covered_iff_denseAt]

theorem obstruction_iff_not_noIdentity (m r : ℕ) :
    Obstruction m r ↔ ¬AlgebraicBoundary.NoIdentity m r := by
  unfold Obstruction AlgebraicBoundary.NoIdentity
  rw [chart_eq]
  push Not
  exact exists_congr fun _ => and_comm

#print axioms MF25.Transfer.can_iff
#print axioms MF25.chart_eq
#print axioms MF25.covered_iff_denseAt
#print axioms MF25.d_eq_XuWang
#print axioms MF25.obstruction_iff_not_noIdentity

end MF25
