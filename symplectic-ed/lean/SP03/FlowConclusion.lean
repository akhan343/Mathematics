module
public import SP03.FlowFreeFinal
public import SP03.FlowOrbitLift
public import SP03.FlowOrbitTwenty
public import SP03.FlowOrbitTwentySeven
public import SP03.FlowPoleSeven
public import SP03.DiagPoleCount

/-! The four orbit bounds and the remaining tests for the thirteenth case. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.PolynomialArc
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2500000

variable {d : I → ℂ}
open Module

/-- All four inputs to the regular-point census are now theorems. -/
theorem packets (a : AlgebraicIndependent ℚ d) : Packets d :=
  ⟨FlowOrbit.eight a,FlowOrbit.Symmetric.twenty_seven a,
    FlowOrbit.Asymmetric.twenty a,FlowFree.free_orbits a⟩

theorem regular_bound (a : AlgebraicIndependent ℚ d) : 30976 ≤ Nat.card (Reg d) :=
  regular a (packets a)

theorem rank_four : 30978 ≤ edDegree 4 := by
  obtain ⟨U,a,_⟩ := witnesses 4
  have v := a.comp (fun i : I => (i,i)) (by intro i j h; exact congrArg Prod.fst h)
  exact (Nat.add_le_add_right (regular_bound v) 2).trans (DiagPole.regular_gap v).1

theorem odd_bound {w : Odd.Recursion.Weights 3} (a : AlgebraicIndependent ℚ w) :
    14401 ≤ Odd.Recursion.remainder w := by
  have g := Odd.Recursion.degree a
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  have t := rank_four
  omega

theorem sector (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    750+Diagonal.defect d ≤ finrank ℂ (mirrorMinus d) :=
  (large_cases a (packets a) f).1

/-- Excludes 14, 15 and 16 using only the two equations of a case.
The value of the degree and finiteness are not assumed. -/
theorem at_most_thirteen (a : AlgebraicIndependent ℚ d) {k : ℕ} (l : loss d = 32*k)
    (h : finrank ℂ (mirrorMinus d) + k = 763) : k ≤ 13 := by
  have r := rank_four
  have p : 0 < finrank ℂ (A d) := by unfold loss at l; omega
  let := Module.finite_of_finrank_pos p
  have f := (Diagonal.finite_iff a).mpr inferInstance
  have b := sector a f
  omega

theorem window (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (b : edDegree 4 ≤ 31393) :
    Census32.U d = 8 ∧ Census32.V d ≤ 28 ∧ Census32.W d ≤ 23 ∧ Census32.Z d ≤ 326 ∧
    Diagonal.defect d ≤ 12 ∧ Nat.card (Diagonal.Singular d) ≤ 192 ∧
    (nilradical (A d))^12 = 0 ∧ 750 ≤ finrank ℂ (mirrorMinus d) ∧
    finrank ℂ (mirrorMinus d) ≤ 762 ∧ loss d ≤ 416 := by
  have k := Diagonal.character_count a f
  unfold Census32.units at k
  have j := DiagPole.strict a f
  have w := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  obtain ⟨u,v,r,z⟩ := packets a
  obtain ⟨n,y⟩ := degree_even (m:=4) (by decide)
  have c := Diagonal.singular_card a f
  have t := Diagonal.singular_bound a f
  have h : Diagonal.defect d ≤ 12 := by omega
  have p := Diagonal.exponent a f (by decide : 12>0) h
  exact ⟨by omega,by omega,by omega,by omega,h,by omega,p,by omega,by omega,by omega⟩

theorem remaining_cases (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    GenericCount 4 31392 ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧
      finrank ℂ (mirrorMinus d) + k = 763 ∧ loss d = 32*k := by
  rw [DiagPole.corrected_target a f]
  constructor
  · rintro ⟨k,x,y,z⟩
    exact ⟨k,x,at_most_thirteen a z y,y,z⟩
  rintro ⟨k,x,_,y,z⟩
  exact ⟨k,x,y,z⟩

/-- Both rank conditions include multiplicities. A finite fibre already
follows from the positive character dimension in the reverse direction. -/
theorem complete_iff (a : AlgebraicIndependent ℚ d) :
    (GenericCount 4 31392 ∧ Thirteen d) ↔
      loss d = 416 ∧ finrank ℂ (mirrorMinus d) = 750 := by
  constructor
  · rintro ⟨_,_,_,_,_,l,k,_⟩
    exact ⟨l,k⟩
  rintro ⟨l,k⟩
  have p : 0 < finrank ℂ (mirrorMinus d) := by omega
  have f := (Diagonal.finite_iff_positive a).mpr p
  have b := Diagonal.degree_of_positive a p
  have g : GenericCount 4 31392 := generic_iff_degree.mpr (by omega)
  obtain ⟨_,_,u,o,w,i,r⟩ := (all_cases a f (packets a) l.ge).mp g
  have c := Census32.census a
  have m := (Diagonal.reduced_iff a f).mpr r
  have q := Diagonal.singular_count a f
  have y := length_thirty_two a f
  exact ⟨g,f,r,by omega,by omega,l,k,u,o,w,i,fun _ => by omega,fun _ _ e h =>
    (loss_eq_poles f e h).symm.trans l⟩

theorem from_through (a : AlgebraicIndependent ℚ d)
    (t : ∀ x : Fiber d, Through d x.val) (b : edDegree 4 ≤ 31393) :
    GenericCount 4 31392 ∧ Thirteen d := by
  have p := packets a
  have l := degree_lower a p t
  obtain ⟨n,y⟩ := degree_even (m:=4) (by decide)
  have g : GenericCount 4 31392 := generic_iff_degree.mpr (by omega)
  obtain ⟨f,r,z,j,v,k⟩ := sharp a p t g
  obtain ⟨_,_,u,o,w,i,_⟩ := (all_cases a f p (le_of_eq v.symm)).mp g
  exact ⟨g,f,r,z,j,v,k,u,o,w,i,unique_case a p t g,fun _ _ e m =>
    (loss_eq_poles f e m).symm.trans v⟩

/-- This lower bound needs no identification of an Euler characteristic. -/
theorem from_tests (a : AlgebraicIndependent ℚ d) (c : Check d (FlowPole.SevenTests d)) :
    31392 ≤ edDegree 4 :=
  degree_lower a (packets a) (FlowPole.seven_through a c)

theorem thirteen (a : AlgebraicIndependent ℚ d) (c : Check d (FlowPole.SevenTests d))
    (b : edDegree 4 ≤ 31393) :
    GenericCount 4 31392 ∧ Thirteen d :=
  from_through a (FlowPole.seven_through a c) b

theorem via_indices (a : AlgebraicIndependent ℚ d) (c : Check d (FlowPole.SevenTests d))
    (j : Merge.Localizes 3) (k : Merge.Localizes 4) :
    GenericCount 4 31392 ∧ Thirteen d ∧
    (∀ w : Odd.Recursion.Weights 3, AlgebraicIndependent ℚ w →
      Odd.Recursion.remainder w = 14608) ∧
    (∀ U : M, AlgebraicIndependent ℚ (flat U) →
      ∀ v : Flags.Choices U, Merge.Integral v) ∧
    ¬(∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have b := Merge.degree_from_localization j k
  obtain ⟨g,t⟩ := thirteen a c (by omega)
  exact ⟨g,t,fun _ i => (Odd.Recursion.four i).mp g,fun _ u v =>
    (Merge.Pack.integral_iff_degree u v).mpr g,SP03.incompatible g⟩

theorem via_uniform (a : AlgebraicIndependent ℚ d) (u : FlowPole.Uniform d)
    (b : edDegree 4 ≤ 31393) : GenericCount 4 31392 ∧ Thirteen d :=
  from_ceiling a (packets a) (FlowPole.local_of_charts a u) b

#print axioms packets
#print axioms rank_four
#print axioms at_most_thirteen
#print axioms via_indices

end SP03.Series.DiagPhase.PolynomialArc
end
