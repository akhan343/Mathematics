module
public import SP03.ThreePole

/-! Reciprocity and diagonal vanishing on the original symplectic critical correspondence. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


theorem symplectic_envelope {V X : ComplexMat m} (c : critical V X) (d : Derivation ℚ ℂ ℂ) :
    d (value V X) = 2 * pairing (V-X) (md d V) := by
  have k : pairing (V-X) (md d X)=0 := by
    obtain ⟨H,t,g⟩ := md_tangent d c.1
    rw [g]; exact c.2 H t
  rw [envelope,← neg_sub V X,pairing,transpose_neg,neg_mul,trace_neg,Matrix.mul_sub,trace_sub,
    show ((V-X)ᵀ*md d X).trace=0 from k,zero_sub,neg_neg]
  rfl

theorem critical_reciprocal {U Z : ComplexMat m} (c : critical U Z) (d e : Derivation ℚ ℂ ℂ) :
    pairing (md d Z) (md e U)=pairing (md d U) (md e Z) := by
  have h := symplectic_envelope c ⁅d,e⁆
  have k : md ⁅d,e⁆ U=md d (md e U)-md e (md d U) := rfl
  have sub (A B V : ComplexMat m) : pairing (A-B) V = pairing A V-pairing B V := by
    rw [pairing,transpose_sub,Matrix.sub_mul,trace_sub]; rfl
  have sub' (A B V : ComplexMat m) : pairing V (A-B) = pairing V A-pairing V B := by
    rw [pairing,Matrix.mul_sub,trace_sub]; rfl
  rw [Derivation.commutator_apply,symplectic_envelope c,symplectic_envelope c,two_mul,two_mul,map_add,
    map_add,md_pairing,md_pairing,md_sub0,md_sub0,k,sub (md d U),sub (md e U),sub',pairing_swap (md e U) (md d U),
    pairing_swap (md e Z) (md d U)] at h
  apply sub_eq_zero.mp
  apply add_self_eq_zero.mp
  linear_combination -h

theorem critical_symmetry (h : critical (f.mapMatrix U) (f.mapMatrix Z))
    (D E : Derivation ℚ F F) :
    pairing (md D Z) (md E U) = pairing (md D U) (md E Z) := by
  have g := critical_reciprocal h (push f D) (push f E)
  simp only [md_push,pair_map,f.injective.eq_iff] at g
  exact g

theorem critical_perpendicular (h : critical (f.mapMatrix U) (f.mapMatrix Z))
    (l : low q Z) (k : q ≠ 0) (b : low 0 U)
    (δ : Derivation ℚ ℂ ℂ) :
    pairing (Series.part q Z) (md δ (Series.part 0 U))=0 := by
  have t := congrArg (fun x : F => x.coeff q) (critical_symmetry h (differentiate 1 0)
    (differentiate 0 δ))
  rw [pair_part (low_diff _ _ l) (low_diff _ _ b),
    pair_part' (low_diff _ _ b) (low_diff _ _ l),constant_diff,euler_part,euler_part] at t
  simpa [pairing,transpose_smul,Matrix.smul_mul,trace_smul,k] using t

theorem critical_zero_diagonal {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d)
    (h : critical (f.mapMatrix U) (f.mapMatrix Z))
    (l : low q Z) (k : q ≠ 0) (b : over (diagonal d) U)
    (i : Idx m) : Series.part q Z i i=0 := by
  obtain ⟨δ,w⟩ := independent_free a (fun j => if j=i then 1 else 0)
  have w' : md δ (diagonal d)=Matrix.single i i 1 := by
    ext j k
    by_cases e : j=k
    · subst k
      simp [md,w,Matrix.single_apply,eq_comm]
    simp [md,diagonal_apply_ne _ e,Matrix.single_apply]
    grind
  have t := critical_perpendicular h l k b.1 δ
  rwa [b.2,w',pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at t


end Pole

end SP03.Series.Gauge.Plane
end

