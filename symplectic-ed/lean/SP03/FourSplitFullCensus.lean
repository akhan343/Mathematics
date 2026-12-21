module
public import SP03.FourSplitLabelsEqual

/-! Exact census for the order-32 group, with no conditions on the nonregular locus. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Census32

def U (d : I₄ → ℂ) := Nat.card ((symExtra d).Labels 0)
def V (d : I₄ → ℂ) := Nat.card (symExtra d).Unlabeled
def W (d : I₄ → ℂ) := Nat.card ((restExtra d).Labels 0)
def Z (d : I₄ → ℂ) := Nat.card (restExtra d).Unlabeled

theorem sym (v : AlgebraicIndependent ℚ d) :
    Nat.card (SymReg d)=64*U d+16*V d := by
  rw [(symExtra d).split_count,(symExtra d).count_other]
  simp only [Rolls.sym_count v,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    (symExtra d).count_tag 0,show Fintype.card Masks=8 by decide,
    show Fintype.card (Masks × ZMod 2)=16 by decide,U,V]
  ring

theorem rest (v : AlgebraicIndependent ℚ d) :
    Nat.card (Rest d)=128*W d+128*V d+32*Z d := by
  have t (g : Masks) :
      (∑ j : ZMod 2, Nat.card ((restExtra d).Tagged (g,j))) = 16*W d+16*V d := by
    rw [show (Finset.univ : Finset (ZMod 2))={0,1} by decide, Finset.sum_pair (by decide),
      Rolls.rest_count v,Rolls.rest_count v g 1,Imaginary.equal v,
      (restExtra d).count_tag,(symExtra d).count_other]
    rfl
  rw [(restExtra d).split_count,(restExtra d).count_other,Fintype.sum_prod_type]
  simp only [t,Finset.sum_const,Finset.card_univ,smul_eq_mul,show Fintype.card Masks=8 by decide,
    show Fintype.card (Big × ZMod 2)=32 by decide,Z]
  ring

def units (d : I₄ → ℂ) := 16*U d + 8*V d + 4*W d + Z d

theorem census (v : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d)=7360+512*U d+256*V d+128*W d+32*Z d := by
  rw [partition_reg v,partition_free v,sym v,rest v]
  ring

theorem thirty_two (v : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d)=7360+32*units d := by
  rw [census v,units]; ring

def deficit (d : I₄ → ℂ) := edDegree 4 - Nat.card (Reg d)

theorem comparison (v : AlgebraicIndependent ℚ d)
    {P : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat P)) (c : Series.Flags.Choices P) :
    Merge.Integral c ↔ 32*units d + deficit d = 24032 := by
  rw [Merge.Pack.integral_iff_degree a c,generic_iff_degree]
  have h := reg_bounds v
  have k := thirty_two v
  unfold deficit
  omega

theorem equivalent (v : AlgebraicIndependent ℚ d)
    {P : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat P)) (c : Series.Flags.Choices P)
    (u : 8 ≤ U d) (r : 27 ≤ V d) (w : 20 ≤ W d) (z : 311 ≤ Z d) :
    Merge.Integral c ↔ deficit d + 32 *
      (16*(U d-8)+8*(V d-27)+4*(W d-20)+(Z d-311)) = 512 := by
  rw [comparison v a c,units]
  omega
end Census32

end SP03.Triple.FourSplit
end
