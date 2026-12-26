module
public import SP03.Blocks
public import SP03.Parity
public import SP03.Tangent
public import SP03.Certificate
public import SP03.OnePoint
public import SP03.SymmetryBound
public import SP03.RankTwo
public import SP03.LinearIntegral
public import SP03.Annulus
public import SP03.ConeTransform
public import SP03.GenericRanks
public import SP03.ValueDiscriminant
public import SP03.TwoCentre
public import SP03.DiagonalLower
public import SP03.CollisionProduct
public import SP03.GraphPlane
public import SP03.GaugeTail
public import SP03.SteinPrimitive
public import SP03.MatchingStrict
public import SP03.PrimeTransfer
public import SP03.PrimeOne
public import SP03.TripleFour
public import SP03.SliceTail
public import SP03.PlaneDecomposition
public import SP03.PlaneTransfer
public import SP03.PlaneProper
public import SP03.PlaneFinite
public import SP03.PlaneDegree
public import SP03.PlaneConsequences
public import SP03.FiberDegree
public import SP03.SparseDegree
public import SP03.SparseRanks
public import SP03.OrbitScores
public import SP03.OrbitBudget
public import SP03.OrbitMinor
public import SP03.CensusPolynomial
public import SP03.ThinTest
public import SP03.CutScores
public import SP03.OddTransfer
public import SP03.FlagMeasure
public import SP03.MergeFractions
public import SP03.MergeGuard
public import SP03.MergeJoint
public import SP03.PackComparison
public import SP03.FlagZeros
public import SP03.FlagCotangent
public import SP03.RayComparison
public import SP03.PolarExample
public import SP03.PolarLines
public import SP03.BallFour
public import SP03.SmallHalf
public import SP03.SmallObstruction
public import SP03.GeoBridgePerturb
public import SP03.AlgBridgeLines
public import SP03.JointUnmarked
public import SP03.FourSplitCensus
public import SP03.GlobalRoute
public import SP03.BoundaryRouteContact
public import SP03.MirrorRouteFlip
public import SP03.FourSplitFullCensus
public import SP03.BoundarySteps
public import SP03.DiagPoleMarked
public import SP03.DiagPhaseDecision
public import SP03.CaseFlowThirteen
public import SP03.FlowRayRequired
public import SP03.JetStationary
public import SP03.JetMarksFinal
public import SP03.JetDeformation
public import SP03.JetEquation
public import SP03.ConeCriterion
public import SP03.FlowTreeChart
public import SP03.SymmetricCutComparison
public import SP03.SymRankResult
public import SP03.SymSyz
public import SP03.SymThreeTrace
public import SP03.SymTracePlaceSteps
public import SP03.SymTraceSpectral
public import SP03.SymTraceResult
public import SP03.SymInputResult
public import SP03.SymExact
public import SP03.SymCanonicalStart
public import SP03.SymCompressTransfer

/-! The first four degrees, the counterexample, and alternative criteria for SP-03. -/
@[expose] public section
noncomputable section
namespace SP03
variable {m d : ℕ}

/-- Completeness of the rank-three count for ordinary transpose. -/
theorem rank_three : GenericCount 3 544 := Triple.Triangle.degree_three

/-- The special datum in the lower certificate need not belong to any
prescribed open set. The upper certificate concerns formal data. -/
def RegularList (m d : ℕ) : Prop :=
  ∃ (U : ComplexMat m) (x : Fin d → ComplexMat m), Function.Injective x ∧
    (∀ i, critical U (x i)) ∧ ∀ i, Function.Injective (linOp U (x i))

theorem list_lower (h : RegularList m d) : d ≤ edDegree m := by
  obtain ⟨U,x,inj,c,r⟩ := h
  exact regular_lower U x inj c fun i =>
    regular_of_surj (LinearMap.surjective_of_injective (r i))

theorem degree_list (m : ℕ) : RegularList m (edDegree m) := by
  obtain ⟨u,g,⟨b⟩⟩ := ((generic_good m).and (generic_iff_open.mp (degree_spec m))).exists
  let e := b.symm.trans (fullEquiv u)
  exact ⟨matrixOf u,fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => (e i).property,fun i => (g _ (e i).property).1.1⟩

theorem two_sided (m d : ℕ) :
    GenericCount m d ↔ RegularList m d ∧
      ∃ p : Polynomial (DataField m), p ≠ 0 ∧ p.natDegree ≤ d ∧ ValueIdentity m p := by
  rw [generic_iff_degree,← sharp_value_criterion]
  exact ⟨fun e => e ▸ ⟨degree_list m,le_rfl⟩,
    fun h => le_antisymm h.2 (list_lower h.1)⟩

/-- A numerical statement at every positive rank, independent of the
degeneration, any characteristic-class argument, and all external files. -/
theorem formal_degree (hm : 0 < m) :
    (∃! d, GenericCount m d) ∧
    GenericCount m (distanceEliminant m).natDegree ∧
    GenericCount m (Module.finrank (DataField m) (GenericRing m)) ∧
    Irreducible (distanceEliminant m) ∧ IsField (GenericRing m) ∧
    Even (edDegree m) ∧ Matching.lower m ≤ edDegree m ∧ edDegree m ≤ 2^(2*m*m) :=
  ⟨degree_unique m,generic_iff_degree.mpr (eliminant_degree m).symm,
    generic_iff_degree.mpr (function_field_degree m).symm,
    eliminant_irreducible m,generic_isField m,degree_even hm,
    Matching.degree_lower m,symmetry_bound m⟩

theorem rank_four_constraints :
    GenericCount 4 (edDegree 4) ∧ Even (edDegree 4) ∧
    7872 ≤ edDegree 4 ∧ 4*edDegree 3+5696 ≤ edDegree 4 ∧ edDegree 4 ≤ 4294967296 :=
  ⟨degree_spec 4,degree_even (by decide),Quartet.rank_four,Quartet.rank_four_step,rank_four_symmetry⟩

/-- Without specifying a distance value, one algebraic point of degree
31,392 suffices to rule out the proposed universal count. -/
theorem rank_four_modular_disproof {p : Polynomial (DataField 4)}
    (d : p.natDegree = 31392) (h : ModularPoint p) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro all
  exact disproof_of_modular_point h (by rw [d,different.1]; decide) (all 4 (by decide))

/-- A common regular list and a matching modulus give equality even
without any normalization of the reconstructed distance. -/
theorem rank_four_modular :
    GenericCount 4 31392 ↔ RegularList 4 31392 ∧
      ∃ p : Polynomial (DataField 4), p.natDegree = 31392 ∧ ModularPoint p := by
  constructor
  · intro g
    obtain ⟨p,d,x,h,_⟩ := rank_four_single.mp g
    exact ⟨generic_iff_degree.mp g ▸ degree_list 4,p,d,x,h⟩
  · rintro ⟨list,p,d,h⟩
    have u := modular_upper (by omega : 0 < p.natDegree) h
    exact generic_iff_degree.mpr (le_antisymm (u.trans_eq d) (list_lower list))

theorem rank_four_two_sided :
    GenericCount 4 31392 ↔ RegularList 4 31392 ∧
      ∃ p : Polynomial (DataField 4), p ≠ 0 ∧ p.natDegree ≤ 31392 ∧ ValueIdentity 4 p :=
  two_sided 4 31392

theorem rank_four_below_prediction :
    edDegree 4 < prediction 4 ↔
      ∃ p : Polynomial (DataField 4), p ≠ 0 ∧ p.natDegree ≤ 65663 ∧ ValueIdentity 4 p := by
  rw [different.1,← sharp_value_criterion]
  omega

/-- Three modular roots of the compressed systems suffice for an upper bound.
No condition on their scalar values or irreducibility of the moduli is required. -/
theorem compressed_disproof {p q s : Polynomial (DataField 4)}
    (x : 0 < p.natDegree) (y : 0 < q.natDegree) (z : 0 < s.natDegree)
    (u : Series.Gauge.Test (show 2 ≤ 4 by decide) p)
    (v : Series.Gauge.Test (show 3 ≤ 4 by decide) q)
    (w : Series.Gauge.Test (show 4 ≤ 4 by decide) s)
    (b : 4*p.natDegree+2*q.natDegree+s.natDegree ≤ 65583) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro all
  have t := (Series.rank_four_centres _).mp (all 4 (by decide))
  rw [different.1] at t
  have i := Nat.le_of_dvd x u.dvd
  have j := Nat.le_of_dvd y v.dvd
  have k := Nat.le_of_dvd z w.dvd
  omega

end SP03
end
