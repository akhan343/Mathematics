module
public import SP03.SmallLevels
public import SP03.SmallPole
public import SP03.PackComparison

/-! An exact decomposition into finite levels and pole ranks.
The last numerical comparison is an equivalence, not a count of the residual sets. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Ray Polynomial
open scoped Polynomial.Bivariate

variable {m : ℕ} {U : ComplexMat m} {P : ℂ[X][Y]}

def strata (U : ComplexMat m) (j : ℕ) := Nat.card {x : Limits U // score x.val=level m j}
def poles (U : ComplexMat m) (r : ℕ) :=
  Nat.card {x : Escaping U // (part (-1) x.val.val).rank = r}

theorem disjoint_sum {α ι : Type} [Finite α] [Fintype ι] (p : ι → α → Prop)
    (e : ∀ x, ∃! i, p i x) :
    Nat.card α = ∑ i, Nat.card {x // p i x} := by
  classical
  let := Fintype.ofFinite α
  choose f h g using e
  have q (i) (x) : (f x=i) ↔ p i x :=
    ⟨fun t => t ▸ h x,fun t => (g x i t).symm⟩
  let b : (Σ i, {x // p i x}) ≃ α :=
    (Equiv.sigmaCongrRight (fun i => Equiv.subtypeEquivRight fun x => (q i x).symm)).trans
      (Equiv.sigmaFiberEquiv f)
  rw [← Nat.card_congr b,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

theorem levels_sum (a : AlgebraicIndependent ℚ (flat U)) :
    Nat.card (Limits U) = ∑ j : Fin (m+1), strata U j := by
  let := finite_limits a
  apply disjoint_sum (fun j : Fin (m+1) => fun x : Limits U => score x.val = level m j)
  intro x
  obtain ⟨j,l,v⟩ := allowed x.property
  refine ⟨⟨j,Nat.lt_succ_of_le l⟩,v,?_⟩
  intro k t
  change score x.val=level m k.val at t
  have d : (k.val:ℂ) = (j:ℂ) := by
    unfold level at t v
    linear_combination (t-v)/4
  apply Fin.ext
  exact_mod_cast d

theorem poles_sum (a : AlgebraicIndependent ℚ (flat U)) :
    Nat.card (Escaping U) = ∑ k : Fin (m-1), poles U (k.val+2) := by
  obtain ⟨v⟩ := size a
  let := Fintype.ofEquiv _ v.symm
  apply disjoint_sum (fun k : Fin (m-1) => fun x : Escaping U =>
    (part (-1) x.val.val).rank=k.val+2)
  intro x
  have l := pole_rank a x
  have g : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
  have j := (shrinking_dichotomy x.val.property g (by norm_num)
    (by rwa [scale,shrinking_data,part_mono])).resolve_left x.property
  have u := Series.rank_bound j.2.2.1
  refine ⟨⟨(part (-1) x.val.val).rank-2,by omega⟩,?_,?_⟩
  · exact (Nat.sub_add_cancel l).symm
  intro i y
  apply Fin.ext
  simp only
  omega

theorem split_degree (a : AlgebraicIndependent ℚ (flat U)) :
    edDegree m = (∑ j : Fin (m+1), strata U j) +
      ∑ k : Fin (m-1), poles U (k.val+2) := by
  rw [← levels_sum a,← poles_sum a,total a]

theorem end_levels (a : AlgebraicIndependent ℚ (flat U)) :
    strata U 0=2^m ∧ strata U m=2^m := by
  obtain ⟨P,b⟩ := exists_pencil a
  unfold strata
  rw [← mult_level a b (level_algebraic m 0),← mult_level a b (level_algebraic m m),
    show level m 0=extreme m 1 by simp [level,extreme],
    show level m m=extreme m (-1) by unfold level extreme; ring]
  exact ⟨extreme_multiplicity a b (by norm_num),extreme_multiplicity a b (by norm_num)⟩

section Four
variable {V : ComplexMat 4}

def rest (V : ComplexMat 4) :=
  strata V 1 + strata V 2 + strata V 3 + poles V 2 + poles V 3 + poles V 4

theorem four_total (a : AlgebraicIndependent ℚ (flat V)) :
    edDegree 4 = 32 + rest V := by
  have k := split_degree a
  norm_num [Fin.sum_univ_succ,(end_levels a).1,(end_levels a).2] at k
  unfold rest
  omega

theorem four_odd (a : AlgebraicIndependent ℚ (flat V)) {w : Odd.Recursion.Weights 3}
    (i : AlgebraicIndependent ℚ w) :
    rest V = 2144 + 2 * Odd.Recursion.remainder w := by
  have h := Odd.Recursion.degree i
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide,four_total a] at h
  omega

theorem integral_iff (a : AlgebraicIndependent ℚ (flat V)) (v : Flags.Choices V) :
    Merge.Integral v ↔ rest V=31360 := by
  rw [Merge.Pack.integral_iff_degree a v,generic_iff_degree,four_total a]
  omega

end Four
end SP03.Series.Small
end
