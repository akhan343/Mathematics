module
public import SP03.OddSample

/-! A single odd eigenspace in rank four determines the generic count, including multiplicities. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching Triple.Census
namespace Split
variable {U : ComplexMat 4}

theorem finite (a : Sample Cut.support U) : Finite (Roots U) := by
  have q := Cut.projective (Cut.powers_test Cut.Verify.certificate)
  have b : ∀ i j, (i,j)∉Cut.support → Cut.liftZ Cut.witness ℂ i j=0 :=
    fun i j h => (congrArg (Int.castRingHom ℂ) (Cut.supported i j h)).trans (map_zero _)
  let : Finite (Sol U) := sample_finite a (sample_integral a (sample_clear a q b))
  let e (i : Roots U) : Sol U := ⟨i.val,Triple.Asym.zero_iff.mpr i.property⟩
  exact Finite.of_injective e fun _ _ t => Subtype.ext (congrArg (fun x : Sol U => x.val) t)

theorem fixed_length (a : Sample Cut.support U) :
    Nat.card (signs (marked a.off)).Fix=2176 ∧
      ∀ i : (signs (marked a.off)).Fix, Simple U i.val.val := by
  let := finite a
  exact fixed a _

abbrev part (a : Sample Cut.support U) := (signs (marked a.off)).odd

theorem degree (a : Sample Cut.support U) : edDegree 4=2176 + 2*finrank ℂ (part a) := by
  let := finite a
  obtain ⟨r,v⟩ := Cut.length (Cut.powers_test Cut.Verify.certificate) Cut.supported a
  let := r
  obtain ⟨n,g⟩ := fixed_length a
  rw [← v,(signs (marked a.off)).length g,n]

theorem exact_iff (a : Sample Cut.support U) :
    GenericCount 4 31392 ↔ finrank ℂ (part a)=14608 := by
  rw [generic_iff_degree,degree a]
  omega

theorem prediction_iff (a : Sample Cut.support U) :
    GenericCount 4 (prediction 4) ↔ finrank ℂ (part a)=31744 := by
  rw [generic_iff_degree,degree a,SP03.different.1]
  omega

theorem refute (a : Sample Cut.support U) (h : finrank ℂ (part a) ≠ 31744) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) :=
  fun all => h ((prediction_iff a).mp (all 4 (by decide)))

end Split

end SP03.Odd
