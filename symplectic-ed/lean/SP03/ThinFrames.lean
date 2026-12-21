module
public import SP03.CentreCertificate
public import SP03.Irreducible

/-! Rank factorizations on the two isotropic cones. Both frames
have left inverses, also when the number of columns is zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Module
variable {m r : ℕ}

abbrev Thin (m r : ℕ) := Matrix (Idx m) (Fin r) ℂ
def IsFrame (A : Thin m r) := Aᵀ*std m ℂ*A=0 ∧ ∃ D : Thin m r, Dᵀ*A=1

theorem thin_factor (Z : ComplexMat m) (e : Z.rank=r) :
    ∃ A B D E : Thin m r, Z=A*Bᵀ ∧ Dᵀ*A=1 ∧ Eᵀ*B=1 := by
  let f := Z.toLin'
  let W := LinearMap.range f
  have h : finrank ℂ W = finrank ℂ (Fin r → ℂ) := by
    rw [finrank_pi,Fintype.card_fin]
    exact (finrank_range_mulVecLin Z).trans e
  let w := LinearEquiv.ofFinrankEq _ _ h
  let a := W.subtype.comp w.symm.toLinearMap
  let b := w.toLinearMap.comp f.rangeRestrict
  have ia : Function.Injective a := Subtype.val_injective.comp w.symm.injective
  have sb : Function.Surjective b := w.surjective.comp f.surjective_rangeRestrict
  obtain ⟨c,u⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ia)
  obtain ⟨d,v⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sb)
  have g : a.comp b = f := by
    apply LinearMap.ext
    intro x
    funext i
    change (w.symm (w (f.rangeRestrict x))).val i = _
    rw [w.symm_apply_apply]; rfl
  refine ⟨a.toMatrix',b.toMatrix'ᵀ,c.toMatrix'ᵀ,d.toMatrix',?_,?_,?_⟩
  · rw [transpose_transpose,← LinearMap.toMatrix'_comp,g]
    exact (LinearMap.toMatrix'_toLin' _).symm
  · rw [transpose_transpose,← LinearMap.toMatrix'_comp,u,LinearMap.toMatrix'_id]
  · rw [← transpose_mul,← LinearMap.toMatrix'_comp,v,LinearMap.toMatrix'_id,transpose_one]

variable {A B C D : Thin m r} {Z U : ComplexMat m} {G : ComplexMat m}
theorem back_pair (e : Dᵀ*B=1) : Bᵀ*D=1 := by
  simpa using congrArg Matrix.transpose e

theorem frame_of_factor (v : ∃ C : Thin m r, Cᵀ*A=1) (e : Dᵀ*B=1)
    (z : (A*Bᵀ)ᵀ*std m ℂ*(A*Bᵀ)=0) : IsFrame A := by
  refine ⟨?_,v⟩
  have h : A*Bᵀ*D=A := by rw [Matrix.mul_assoc,back_pair e,Matrix.mul_one]
  have k := congrArg (fun M => Dᵀ*M*D) z
  have eq : (A*Bᵀ*D)ᵀ*std m ℂ*(A*Bᵀ*D)=0 := by
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc,Matrix.mul_zero,Matrix.zero_mul] at k ⊢
    exact k
  rwa [h] at eq

theorem factor_central (c : central U Z) (e : Z.rank=r) :
    ∃ A B : Thin m r, IsFrame A ∧ IsFrame B ∧ Z=A*Bᵀ := by
  obtain ⟨A,B,C,D,rfl,g,h⟩ := thin_factor Z e
  refine ⟨A,B,frame_of_factor ⟨C,g⟩ h c.1.1,frame_of_factor ⟨D,h⟩ g ?_,rfl⟩
  simpa only [transpose_mul,transpose_transpose] using c.2.1

theorem IsFrame.act (a : IsFrame A) (s : Sp G) : IsFrame (G*A) := by
  obtain ⟨C,k⟩ := a.2
  constructor
  · rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ),
        ← Matrix.mul_assoc Gᵀ,← Matrix.mul_assoc Gᵀ,show Gᵀ*std m ℂ*G=_ from s,
        ← Matrix.mul_assoc,a.1]
  · refine ⟨(Cᵀ*sharp G)ᵀ,?_⟩
    rw [transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (sharp G),sharp_sp.mp s,Matrix.one_mul,k]

theorem IsFrame.orth (a : IsFrame A) (i j : Fin r) : SP03.form (A.col i) (A.col j)=0 := by
  have h := congrArg (fun M => M i j) a.1
  rw [Matrix.mul_assoc] at h
  exact h

theorem IsFrame.dual (a : IsFrame A) (i : Fin r) :
    ∃ w : Vec m, ∀ j, SP03.form w (A.col j)=if i=j then 1 else 0 := by
  obtain ⟨C,h⟩ := a.2
  refine ⟨(std m ℂ*C).col i,fun j => ?_⟩
  have e : (std m ℂ*C)ᵀ*(std m ℂ*A)=1 := by
    rw [transpose_mul,std_transpose,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ),
        std_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,neg_neg,h]
  exact (congrArg (fun M => M i j) e).trans Matrix.one_apply
end SP03.Series
end
