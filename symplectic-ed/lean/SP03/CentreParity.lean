module
public import SP03.ScalarRanks
public import SP03.Parity

/-! Each positive rank has an even generic count. The antilinear
involution has a dense set of fixed data but no nonzero fixed limit. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {U Z : ComplexMat m}

theorem central_twist (c : central U Z) : central (twist U) (twist Z) ∧
    (twist Z).rank=Z.rank := by
  have b : central (barMat m U) (barMat m Z) :=
    change_centre U Z (RingHom.id _) (starRingEnd ℂ) c
  have g : Sp (std m ℂ) := by simp [Sp]
  have h : Sp (-std m ℂ) := by simp [Sp]
  have e (M : ComplexMat m) :
      carry (std m ℂ) (-std m ℂ) (barMat m M)=twist M := by simp [twist,carry]
  have f : covary (std m ℂ) (-std m ℂ) (barMat m U-barMat m Z)=twist U-twist Z := by
    simp [covary,sharp,twist,Matrix.mul_sub,Matrix.sub_mul]
  have p := (incident_iff.mp b).move g h
  rw [e,f] at p
  refine ⟨incident_iff.mpr p,?_⟩
  rw [← e,carry_rank g h,barMat,RingHom.mapMatrix_apply,rank_map]

theorem central_fixed (c : central U Z) (e : twist Z=Z) : Z=0 := by
  have b : barMat m Z=std m ℂ*Z*std m ℂ := by
    conv => rhs; rw [← e]
    exact (sandwich _).symm
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  change (barMat m Z)ᵀ * Z = _
  rw [b,transpose_mul,transpose_mul,std_transpose,mul_neg,neg_mul_neg,
    Matrix.mul_assoc,c.1.1,mul_zero]

theorem centre_even (m : ℕ) (h : 0 < r) : Even (centreCount m r) := by
  obtain ⟨p,n,l⟩ := centre_generic m r
  obtain ⟨u,w⟩ := (show OnOpen fun v => MvPolynomial.eval v p ≠ 0 from
    ⟨p,n,fun _ e => e⟩).exists
  obtain ⟨V,f,t⟩ := fixed_dense p (matrixOf u) w
  obtain ⟨b⟩ := (show Nonempty (Centre V r ≃ Fin (centreCount m r)) from l (flat V) t)
  let j (z : Centre V r) : Centre V r :=
    ⟨twist z.val,by simpa only [f] using (central_twist z.property.1).1,
      (central_twist z.property.1).2.trans z.property.2⟩
  apply even_involution (fun i => b (j (b.symm i)))
  · intro i
    dsimp only
    rw [b.symm_apply_apply,show j (j (b.symm i)) = b.symm i from
      Subtype.ext (twist_twice _),b.apply_symm_apply]
  · intro i e
    have k := b.injective (e.trans (b.apply_symm_apply i).symm)
    have z := central_fixed (b.symm i).property.1 (congrArg Subtype.val k)
    have a := (b.symm i).property.2
    rw [z,rank_zero] at a
    exact h.ne a

theorem centre_at_least_two (p : 0 < r) (h : r ≤ m) : 2 ≤ centreCount m r := by
  obtain ⟨k,e⟩ := centre_even m p
  have := centre_positive h
  omega

theorem even_extension {L : Type} [Field L] [Algebra (DataField m) L]
    [FiniteDimensional (DataField m) L] {X : Mat m L} (p : 0 < r)
    (h : FieldCentre m r X) : Even (Module.finrank (DataField m) L) := by
  obtain ⟨k,e⟩ := centre_dvd_extension h
  rw [e]
  exact (centre_even m p).mul_right _

theorem even_scalar {p : Polynomial (DataField m)} (s : 0 < r)
    (c : CentreCheck m r p) : Even p.natDegree := by
  rw [← centre_sound c]
  exact centre_even m s

end SP03.Series
end
