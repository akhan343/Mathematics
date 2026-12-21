module
public import SP03.TwoStrata

/-! Complementary Lagrangian projections, constructed by averaging a
retraction with the adjoint of its complement. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Module
variable {m : ℕ} {H A C : ComplexMat m}

theorem inner_inverse {L : Type} [Field L] (H : Mat m L) : ∃ C, H*C*H = H := by
  let f := H.mulVecLin
  obtain ⟨p,hp⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨q,hq⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Matrix.toLin'.symm (p.comp q),Matrix.toLin'.injective ?_⟩
  rw [toLin'_mul,toLin'_mul,LinearEquiv.apply_symm_apply]
  change (f ∘ₗ (p ∘ₗ q)) ∘ₗ f = f
  apply LinearMap.ext
  intro x
  have k : q (f x) = f.rangeRestrict x := DFunLike.congr_fun hq (f.rangeRestrict x)
  have t : f (p (f.rangeRestrict x)) = f x := congrArg Subtype.val
    (DFunLike.congr_fun hp (f.rangeRestrict x))
  simp only [LinearMap.comp_apply,k,t]

theorem lagrange_range (l : H.rank = m) (z : sharp H * H = 0) :
    LinearMap.range H.mulVecLin = LinearMap.ker (sharp H).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [LinearMap.range_le_ker_iff,← mulVecLin_mul,z]
    simp
  · have e := (sharp H).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,rank_sharp,l,finrank_fintype_fun_eq_card,
      show Fintype.card (Idx m) = m+m by simp [Idx]] at e
    rw [finrank_range_mulVecLin,l]
    omega

theorem lagrange_image (l : H.rank = m) (z : sharp H * H = 0) (e : H*C*H=H)
    (a : sharp H*A=0) : H*C*A=A := by
  have h : LinearMap.range A.mulVecLin ≤ LinearMap.range H.mulVecLin := by
    rw [lagrange_range l z,LinearMap.range_le_ker_iff,← mulVecLin_mul,a]
    simp
  apply Matrix.toLin'.injective
  rw [toLin'_mul]
  apply LinearMap.ext
  intro x
  obtain ⟨y,t⟩ := h (show A.mulVecLin x ∈ _ from ⟨x,rfl⟩)
  change (H*C).mulVecLin (A.mulVecLin x) = A.mulVecLin x
  rw [← t,← LinearMap.comp_apply,← mulVecLin_mul,e]

theorem lagrange_projection (l : H.rank=m) (z : sharp H*H=0) (e : H*C*H=H) :
    ∃ G, G*H=H ∧ H*C*G=G ∧ sharp G+G=1 ∧ G*G=G := by
  let A := H*C
  have ah : A*H = H := e
  have ha : sharp A * H = 0 := by
    rw [show A = _ from rfl,sharp_mul,Matrix.mul_assoc,z,mul_zero]
  let G := (2:ℂ)⁻¹ • (A + (1-sharp A))
  have gh : G*H = H := by
    rw [show G = _ from rfl,Matrix.smul_mul,Matrix.add_mul,ah,Matrix.sub_mul,
      one_mul,ha,sub_zero,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  have sh : sharp G+G=1 := by
    rw [show G = _ from rfl,sharp_smul,sharp_add,sharp_sub,sharp_one,sharp_sharp,
      ← smul_add,show sharp A + (1-A)+(A+(1-sharp A)) = 1+1 by abel,
      ← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  have hg : sharp H*G=0 := by
    have v := congrArg sharp gh
    rw [sharp_mul] at v
    rw [← sub_eq_of_eq_add' sh.symm,Matrix.mul_sub,mul_one,v,sub_self]
  have ag := lagrange_image l z e hg
  have gg := lagrange_image l z (C:=C*G) (by rw [← Matrix.mul_assoc H C,ag,gh]) hg
  exact ⟨G,gh,ag,sh,by rwa [← Matrix.mul_assoc H C,ag] at gg⟩

theorem lagrange_partner (l : H.rank=m) (z : sharp H*H=0) (w : H*sharp H=0) :
    ∃ K, sharp K*K=0 ∧ sharp H*K + sharp K*H=1 ∧
      H*sharp K + K*sharp H=1 ∧ K*sharp K=0 := by
  obtain ⟨C,e⟩ := inner_inverse H
  obtain ⟨G,gh,ag,sg,gg⟩ := lagrange_projection l z e
  have t : sharp H * sharp C * sharp H = sharp H := by
    simpa only [sharp_mul,Matrix.mul_assoc] using congrArg sharp e
  obtain ⟨D,dh,bd,sd,dd⟩ := lagrange_projection
    (by rw [rank_sharp,l]) (by rw [sharp_sharp,w]) t
  have hd : H * sharp D=H := by simpa only [sharp_mul,sharp_sharp] using congrArg sharp dh
  have db : sharp D * C * H = sharp D := by
    simpa only [sharp_mul,sharp_sharp,Matrix.mul_assoc] using congrArg sharp bd
  let K := sharp G * sharp C * D
  have hk : H*sharp K = G := by
    rw [show K = _ from rfl,sharp_mul,sharp_mul,sharp_sharp,sharp_sharp,
      ← Matrix.mul_assoc,hd,← Matrix.mul_assoc,ag]
  have kh : sharp K*H = sharp D := by
    rw [show K = _ from rfl,sharp_mul,sharp_mul,sharp_sharp,sharp_sharp,
      Matrix.mul_assoc,Matrix.mul_assoc,gh,← Matrix.mul_assoc,db]
  have a : G * sharp G = 0 := by
    rw [eq_sub_of_add_eq sg,Matrix.mul_sub,mul_one,gg,sub_self]
  have b : D * sharp D = 0 := by
    rw [eq_sub_of_add_eq sd,Matrix.mul_sub,mul_one,dd,sub_self]
  have x : sharp H*K=D := by simpa only [sharp_mul,sharp_sharp] using congrArg sharp kh
  have y : K*sharp H=sharp G := by simpa only [sharp_mul,sharp_sharp] using congrArg sharp hk
  refine ⟨K,?_,by rw [x,kh,add_comm,sd],by rw [hk,y,add_comm,sg],?_⟩
  · simp only [K,sharp_mul,sharp_sharp,Matrix.mul_assoc,← Matrix.mul_assoc G (sharp G),
      a,zero_mul,mul_zero]
  · simp only [K,sharp_mul,sharp_sharp,Matrix.mul_assoc,← Matrix.mul_assoc D (sharp D),
      b,zero_mul,mul_zero]

end SP03.Series
end
