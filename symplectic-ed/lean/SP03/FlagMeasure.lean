module
public import SP03.FlagFixed
public import SP03.MergeJoint

/-! From the genuine fixed transverse subspaces over every center to the odd dimension. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Merge Filter Topology
variable {j : ℕ}

def FixedOver (v : Frames U j) (k : ℕ) :=
  Σ z : Centre U j, Fixed U z.val (v.l z.val) (v.r z.val) k

def fixedToProduct (v : Frames U j) (k : ℕ) :
    FixedOver v k ≃ Centre U j × ↥(lists (m-j) k) :=
  (Equiv.sigmaCongrRight fun z : Centre U j =>
      classify (v.valid z.val z.property.2 z.property.1) k).trans
    (Equiv.sigmaEquivProd (Centre U j) ↥(lists (m-j) k))

def fixedToPacket (a : AlgebraicIndependent ℚ (flat U)) (v : Frames U j)
    (h : 0<j) (k : ℕ) : FixedOver v k ≃ Packet v k :=
  (fixedToProduct v k).trans (packetEquiv a v h k).symm

theorem fixed_total (a : AlgebraicIndependent ℚ (flat U)) (v : Frames U j) (k : ℕ) :
    Finite (FixedOver v k) ∧
    Nat.card (FixedOver v k) = centreCount m j * (lists (m-j) k).card := by
  let := finite_centre a j
  exact ⟨Finite.of_equiv _ (fixedToProduct v k).symm,by
    rw [Nat.card_congr (fixedToProduct v k),Nat.card_prod,centre_card a,Nat.card_eq_fintype_card,
      Fintype.card_coe]⟩

def fixedIndex (v : Choices U) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, (-1:ℤ)^i * Nat.card (FixedOver (v (i+1)) (r-(i+1)))

theorem fixed_index (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) (r : ℕ) :
    fixedIndex v r = index v r := by
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun x : ℕ => (-1:ℤ)^i * x) (Nat.card_congr (fixedToPacket a (v (i+1)) (Nat.succ_pos i) _))

theorem fixed_odd {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U)
    {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    2*(Odd.Recursion.remainder w:ℤ)=21008+(4*fixedIndex v 3-fixedIndex v 4) := by
  rw [fixed_index a,fixed_index a]
  exact measured_odd a v i

theorem fixed_q3 {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) {v : Choices U}
    (h : Tendsto difference (𝓝[≠] 0) (𝓝 ((4*fixedIndex v 3-fixedIndex v 4:ℤ):ℂ)))
    {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    Odd.Recursion.remainder w = 14608 ∧ GenericCount 4 31392 ∧
      ¬(∀ n, 1 ≤ n → GenericCount n (prediction n)) := by
  rw [fixed_index a,fixed_index a] at h
  exact joint_q3 a h i

end SP03.Series.Flags
end
