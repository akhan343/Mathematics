module
public import SP03.LocalCorrespondence
public import Mathlib.RingTheory.Derivation.Lie

/-! The differential of any central point kills the normal space.
This also controls the field of definition of the transverse data. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z H P Q V : ComplexMat m}

theorem md_nil (d : Derivation ℚ ℂ ℂ) : md d (0 : ComplexMat m) = 0 := by
  ext; simp [md]
theorem md_sub0 (d : Derivation ℚ ℂ ℂ) (A B : ComplexMat m) : md d (A-B) = md d A-md d B := by
  ext; simp [md]
theorem md_flip (d : Derivation ℚ ℂ ℂ) (H : ComplexMat m) : md d (flipJ H) = flipJ (md d H) := by
  rw [flipJ,md_mul,md_mul,md_std,zero_mul,zero_add,mul_zero,add_zero]; rfl
theorem md_adj (d : Derivation ℚ ℂ ℂ) (H : ComplexMat m) : md d (sharp H) = sharp (md d H) := by
  change md d (-flipJ Hᵀ) = _
  have neg (X : ComplexMat m) : md d (-X) = -md d X := by ext; simp [md]
  rw [neg,md_flip]; rfl

theorem fixed_rank_tangent (d : Derivation ℚ ℂ ℂ) (h : Cut H P) (g : Cut (sharp H) Q) :
    compress P Q (md d H)=0 := by
  obtain ⟨C,e⟩ := inner_inverse H
  have b := congrArg (md d) e
  have z : Q*H=0 := by simpa using g.reverse
  rw [md_mul] at b
  conv => lhs; rw [← b]
  rw [compress,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc Q _ H,Matrix.mul_assoc _ H P,h.zero,mul_zero,
    ← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,z,zero_mul,zero_mul,zero_mul,zero_add]

theorem normal_annihilates (c : central U Z) (n : Normal (flipJ Z) V)
    (d : Derivation ℚ ℂ ℂ) : pairing V (md d Z)=0 := by
  obtain ⟨l,r⟩ := central_isotropic c
  obtain ⟨⟨_,h⟩,⟨_,g⟩⟩ := cuts c
  have t : Infinitesimal (flipJ Z) (md d (flipJ Z)) := by
    constructor
    · simpa only [md_mul,md_adj,md_nil] using congrArg (md d) l
    · simpa only [md_mul,md_adj,md_nil] using congrArg (md d) r
  have b := compressed_trace h g t n
  rw [fixed_rank_tangent d h g,sharp_zero,zero_mul,trace_zero,md_flip,price_trace,
    eq_comm,neg_eq_zero] at b
  exact b

theorem central_envelope (c : central U Z) (d : Derivation ℚ ℂ ℂ) :
    d (value U Z) = 2 * pairing (U-Z) (md d U) := by
  have k := normal_annihilates c (central_normal c) d
  rw [envelope,← neg_sub U Z,pairing,transpose_neg,neg_mul,trace_neg,Matrix.mul_sub,trace_sub,
    show ((U-Z)ᵀ*md d Z).trace=0 from k,zero_sub,neg_neg]
  rfl

theorem md_pairing (d : Derivation ℚ ℂ ℂ) (A B : ComplexMat m) :
    d (pairing A B)=pairing (md d A) B+pairing A (md d B) := by
  rw [pairing,pairing,pairing,← trace_add,show (md d A)ᵀ = md d Aᵀ from rfl,← md_mul]
  simp only [trace,diag_apply,map_sum,md,map_apply]

theorem pairing_swap (A B : ComplexMat m) : pairing A B=pairing B A := by
  rw [pairing,← trace_transpose,transpose_mul,transpose_transpose]; rfl

theorem reciprocal_derivatives (c : central U Z) (d e : Derivation ℚ ℂ ℂ) :
    pairing (md d Z) (md e U)=pairing (md d U) (md e Z) := by
  have h := central_envelope c ⁅d,e⁆
  have k : md ⁅d,e⁆ U=md d (md e U)-md e (md d U) := rfl
  have sub (A B V : ComplexMat m) : pairing (A-B) V = pairing A V-pairing B V := by
    rw [pairing,transpose_sub,Matrix.sub_mul,trace_sub]; rfl
  have sub' (A B V : ComplexMat m) : pairing V (A-B) = pairing V A-pairing V B := by
    rw [pairing,Matrix.mul_sub,trace_sub]; rfl
  rw [Derivation.commutator_apply,central_envelope c,central_envelope c,two_mul,two_mul,map_add,
    map_add,md_pairing,md_pairing,md_sub0,md_sub0,k,sub (md d U),sub (md e U),sub',pairing_swap (md e U) (md d U),
    pairing_swap (md e Z) (md d U)] at h
  apply sub_eq_zero.mp
  apply add_self_eq_zero.mp
  linear_combination -h

theorem central_constant (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (d : Derivation ℚ ℂ ℂ) (n : Normal (flipJ Z) (md d U)) : md d Z=0 := by
  ext i j
  obtain ⟨e,h⟩ := independent_free a (flat (single i j 1))
  have w : md e U=single i j 1 := Matrix.ext fun i j => h (i,j)
  have t := (reciprocal_derivatives c d e).trans (normal_annihilates c n e)
  rwa [w,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at t

end SP03.Series
end
