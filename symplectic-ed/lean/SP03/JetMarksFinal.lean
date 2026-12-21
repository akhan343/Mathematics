module
public import SP03.JetMarked

/-! Four rates and the marked cubic contribution to the rank-four count. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
variable {d : Idx 4 → ℂ}

theorem regular_marked (a : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d) + 288 ≤ edDegree 4 ∧ (Finite (Fiber d) → 288 ≤ loss d) :=
  Mixed.marks_count a (JetMark.marked_pole a)

theorem degree_marked : 31264 ≤ edDegree 4 := by
  obtain ⟨U,a,_⟩ := witnesses 4
  have v := a.comp (fun i : I => (i,i)) (by intro i j h; exact congrArg Prod.fst h)
  exact (Nat.add_le_add_right (PolynomialArc.regular_bound v) 288).trans (regular_marked v).1

theorem odd_marked {w : Odd.Recursion.Weights 3} (a : AlgebraicIndependent ℚ w) :
    14544 ≤ Odd.Recursion.remainder w := by
  have g := Odd.Recursion.degree a
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  have t := degree_marked
  omega

theorem sector_marked (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    7264 + 32 * Module.finrank ℂ (mirrorMinus d) ≤ edDegree 4 ∧
    (GenericCount 4 31392 → 9 ≤ loss d / 32 ∧ Module.finrank ℂ (mirrorMinus d) ≤ 754) := by
  have k := (regular_marked a).2 f
  have g := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  rw [generic_iff_degree]
  constructor
  · omega
  intro l
  constructor <;> omega

open Module
theorem cases_marked (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    GenericCount 4 31392 ↔ ∃ k : ℕ, 9 ≤ k ∧ k ≤ 13 ∧
      finrank ℂ (mirrorMinus d) + k = 763 ∧ loss d = 32*k := by
  rw [PolynomialArc.remaining_cases a f]
  have t := (regular_marked a).2 f
  constructor <;> rintro ⟨k,i,h,q,w⟩ <;> exact ⟨k,by omega,h,q,w⟩

theorem window_marked (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (b : edDegree 4 ≤ 31393) :
    Census32.U d = 8 ∧ Census32.V d ≤ 27 ∧ Census32.W d ≤ 21 ∧ Census32.Z d ≤ 318 ∧
    Diagonal.defect d ≤ 4 ∧ Nat.card (Diagonal.Singular d) ≤ 64 ∧
    (nilradical (A d))^4 = 0 ∧ 750 ≤ finrank ℂ (mirrorMinus d) ∧
    finrank ℂ (mirrorMinus d) ≤ 754 ∧ loss d ≤ 416 := by
  have k := Diagonal.character_count a f
  unfold Census32.units at k
  have j := (regular_marked a).2 f
  have w := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  obtain ⟨u,v,r,z⟩ := PolynomialArc.packets a
  obtain ⟨n,y⟩ := degree_even (m:=4) (by decide)
  have c := Diagonal.singular_card a f
  have t := Diagonal.singular_bound a f
  have h : Diagonal.defect d ≤ 4 := by omega
  have p := Diagonal.exponent a f (by decide : 4>0) h
  exact ⟨by omega,by omega,by omega,by omega,h,by omega,p,by omega,by omega,by omega⟩

#print axioms regular_marked
#print axioms degree_marked
#print axioms odd_marked
#print axioms cases_marked
#print axioms window_marked

end SP03.Series.Jet
end
