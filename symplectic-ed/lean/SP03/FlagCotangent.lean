module
public import SP03.FlagResidue

/-! An all-rank identity for the sum of the cotangent-to-tangent determinant ratios at the auxiliary zeros, with the projective dimension sign. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module Filter Topology
variable {j : ℕ}

def contribution (v : Frames U j) (k : ℕ) (p : Over v k) : ℂ :=
  residue (v.valid p.1.val p.1.property.2 p.1.property.1) p.2.property

def localSum (v : Frames U j) (k : ℕ) : ℂ :=
  ∑ᶠ p : Over v k, contribution v k p

theorem local_sum (a : AlgebraicIndependent ℚ (flat U)) (v : Frames U j) (k : ℕ) :
    localSum v k = (-1:ℂ)^k * Nat.card (Over v k) := by
  let := Finite.of_equiv _ (toFixedOver v k).symm (h := (fixed_total a v k).1)
  let := Fintype.ofFinite (Over v k)
  rw [localSum,finsum_eq_sum_of_fintype]
  simp only [contribution,residue_eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  ring

def bundleDim (m r : ℕ) :=
  2*(r*(2*m-r) - r.choose 2)+(r*r-1)

def cotangentSum (v : Choices U) (r : ℕ) : ℂ :=
  (-1:ℂ)^bundleDim m r * ∑ i ∈ Finset.range r, localSum (v (i+1)) (r-(i+1))

theorem bundle_sign {i r : ℕ} (h : i<r) :
    (-1:ℂ)^bundleDim m r * (-1:ℂ)^(r-(i+1))=(-1:ℂ)^i := by
  rw [← pow_add,neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two i]
  apply congrArg ((-1:ℂ)^·)
  have e : r*r-1 = r-1 + 2*((r-1)*r/2) := by
    have s : (r-1)*r = 2*Fintype.card (Cells r) := by rw [rank_cells,mul_comm]
    have t : r*r = r+(r-1)*r := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.add_sub_of_le (by nlinarith)]
    omega
  unfold bundleDim
  omega

theorem cotangent_index (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) (r : ℕ) :
    cotangentSum v r = (index v r:ℂ) := by
  rw [← fixed_index a,← zero_index,cotangentSum,Finset.mul_sum,zeroIndex,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [local_sum a,← mul_assoc,bundle_sign (Finset.mem_range.mp hi)]
  push_cast
  rfl

theorem integral_iff_cotangent {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U))
    (v : Choices U) :
    Merge.Integral v ↔ 4*cotangentSum v 3 - cotangentSum v 4 = 8208 := by
  rw [cotangent_index a,cotangent_index a,Merge.Pack.integral_iff]
  norm_cast

end SP03.Series.Flags
end
