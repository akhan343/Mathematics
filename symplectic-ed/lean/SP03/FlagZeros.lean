module
public import SP03.FlagVelocity
public import SP03.PackComparison

/-! The right side of equation (14.6) as a signed count of nondegenerate zeros, with the field built from the actual transverse forms. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module Filter Topology
variable {P Q : Plane n} {L R : Rect m n ℂ} {d : Fin n → ℂ}

def fieldAt (P Q : Plane n) : Changes P Q :=
  (vertical P Q).mkQ (diagField n,diagField n)

theorem field_zero (P Q : Plane n) : fieldAt P Q = 0 ↔ stable P ∧ stable Q := by
  change Submodule.Quotient.mk (p:=vertical P Q) (diagField n,diagField n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,← diag_iff,← diag_iff]
  rfl

def TransverseZero (U Z : ComplexMat m) (L R : Rect m n ℂ) (k : ℕ) (P Q : Plane n) :=
  finrank ℂ P=k ∧ finrank ℂ Q=k ∧ nullPlane (Lᵀ*std m ℂ*L) P P ∧
    nullPlane (Rᵀ*std m ℂ*R) Q Q ∧ nullPlane (Lᵀ*(U-Z)*R) P Q ∧ fieldAt P Q = 0

theorem transverse_iff (k : ℕ) :
    TransverseZero U Z L R k P Q ↔ fixedTest U Z L R k P Q := by
  rw [TransverseZero,fixedTest,field_zero]
  tauto

theorem invariant_three (v : Adapted U Z L R d) :
    invariant (Lᵀ*std m ℂ*L) ∧ invariant (Rᵀ*std m ℂ*R) ∧ invariant (Lᵀ*(U-Z)*R) := by
  rw [v.lgram,v.rgram,v.residual]
  refine ⟨invariant_of (jd_zero v.simple),invariant_of std_zero,invariant_of ?_⟩
  intro i j; rw [Matrix.neg_apply,neg_eq_zero,jd_zero v.simple]

def directionsAt (U Z : ComplexMat m) (L R : Rect m n ℂ) (P Q : Plane n) :=
  velocities (Lᵀ*std m ℂ*L) (Rᵀ*std m ℂ*R) (Lᵀ*(U-Z)*R) P Q

theorem field_value (v : Adapted U Z L R d) (P Q : Plane n) :
    fieldAt P Q ∈ directionsAt U Z L R P Q := by
  obtain ⟨a,b,c⟩ := invariant_three v
  exact ⟨_,field_tangent a b c P Q,rfl⟩

theorem transverse_simple (v : Adapted U Z L R d) {k : ℕ}
    (z : TransverseZero U Z L R k P Q) :
    ∃ u : preserves P (diagField n), ∃ w : preserves Q (diagField n),
      ∃ h : ∀ x ∈ directionsAt U Z L R P Q, linField u w x ∈ directionsAt U Z L R P Q,
        Function.Bijective ((linField u w).restrict h) := by
  obtain ⟨a,b,c⟩ := invariant_three v
  have y := (transverse_iff _).mp z
  have u := (diag_iff _).mpr y.1
  have w := (diag_iff _).mpr y.2.1
  exact ⟨u,w,restricts a b c u w,simple a b c u w⟩

abbrev Zeros (U Z : ComplexMat m) (L R : Rect m n ℂ) (k : ℕ) :=
  {p : Plane n × Plane n // TransverseZero U Z L R k p.1 p.2}

def zeroToFixed (U Z : ComplexMat m) (L R : Rect m n ℂ) (k : ℕ) :
    Zeros U Z L R k ≃ Fixed U Z L R k :=
  Equiv.subtypeEquivRight fun _ => transverse_iff _

theorem nondegenerate_count (v : Adapted U Z L R d) (k : ℕ) :
    Finite (Zeros U Z L R k) ∧ Nat.card (Zeros U Z L R k) = (lists n k).card := by
  let e := zeroToFixed U Z L R k
  let := (fixed_count v k).1
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans (fixed_count v k).2⟩

def Over {j : ℕ} (v : Frames U j) (k : ℕ) :=
  Σ z : Centre U j, Zeros U z.val (v.l z.val) (v.r z.val) k

def toFixedOver {j : ℕ} (v : Frames U j) (k : ℕ) :
    Over v k ≃ FixedOver v k :=
  Equiv.sigmaCongrRight fun _ => zeroToFixed _ _ _ _ k

def zeroIndex (v : Choices U) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, (-1:ℤ)^i * Nat.card (Over (v (i+1)) (r-(i+1)))

theorem zero_index (v : Choices U) (r : ℕ) : zeroIndex v r = fixedIndex v r :=
  Finset.sum_congr rfl fun i _ =>
    congrArg (fun x : ℕ => (-1:ℤ)^i * x) (Nat.card_congr (toFixedOver (v (i+1)) _))

theorem eq14_6_iff {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) :
    Merge.Integral v ↔ 4 * zeroIndex v 3 - zeroIndex v 4 = 8208 := by
  rw [Merge.Pack.integral_iff,zero_index,zero_index,fixed_index a,fixed_index a]

end SP03.Series.Flags
end
