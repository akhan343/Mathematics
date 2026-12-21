module
public import SP03.GeoBridgeIncidence

/-! Kernel frames and the linear coordinates of variations fixing a rank-deficient tensor. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

open Module
variable {h : ℕ}
abbrev Box (r h : ℕ) := Matrix (Fin r) (Fin h) ℂ

structure KernelFrame (K : Sq r ℂ) (V G : Box r h) : Prop where
  left : Gᵀ*V=1
  null : Kᵀ*V=0
  full : ∀ x : Fin r → ℂ, Kᵀ *ᵥ x = 0 → V *ᵥ (Gᵀ *ᵥ x) = x

theorem frames (e : h=r-K.rank) : ∃ V G : Box r h, KernelFrame K V G := by
  let f := Kᵀ.toLin'
  let W := LinearMap.ker f
  have j : finrank ℂ W = finrank ℂ (Fin h → ℂ) := by
    have z := f.finrank_range_add_finrank_ker
    have t : finrank ℂ (LinearMap.range f)=K.rank :=
      (finrank_range_mulVecLin _).trans (rank_transpose _)
    rw [t,finrank_pi,Fintype.card_fin] at z
    rw [finrank_pi,Fintype.card_fin]
    change finrank ℂ (LinearMap.ker f) = h
    omega
  let w := LinearEquiv.ofFinrankEq _ _ j
  let a := W.subtype.comp w.symm.toLinearMap
  have ia : Function.Injective a := Subtype.val_injective.comp w.symm.injective
  obtain ⟨c,u⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ia)
  refine ⟨a.toMatrix',c.toMatrix'ᵀ,?_,?_,?_⟩
  · rw [transpose_transpose,← LinearMap.toMatrix'_comp,u,LinearMap.toMatrix'_id]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,toLin'_toMatrix',map_zero]
    exact LinearMap.ext fun x => (w.symm x).property
  intro x k
  let y : W := ⟨x,k⟩
  have b : a (w y) = x := by
    change (w.symm (w y)).val=x
    rw [w.symm_apply_apply]
  rw [transpose_transpose,← Matrix.toLin'_apply,← Matrix.toLin'_apply,
    toLin'_toMatrix',toLin'_toMatrix',← b,← LinearMap.comp_apply (f:=c) (g:=a),u,LinearMap.id_apply]

variable {V T G H : Box r h} {E F P Q : Tall m r ℂ}

theorem KernelFrame.back (v : KernelFrame K V G) : Vᵀ*G=1 := by
  simpa using congrArg transpose v.left

theorem KernelFrame.transpose (v : KernelFrame K V G) : Vᵀ*K=0 := by
  simpa using congrArg Matrix.transpose v.null

theorem KernelFrame.recover (v : KernelFrame K V G) {ι : Type} [Fintype ι]
    {C : Matrix (Fin r) ι ℂ} (b : Kᵀ*C=0) : V*Gᵀ*C=C := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  apply v.full
  rw [Matrix.mulVec_mulVec,b,zero_mulVec]

theorem KernelFrame.expand (v : KernelFrame K V G) {ι : Type} [Fintype ι]
    {C : Matrix ι (Fin r) ℂ} (b : C*K=0) : C*G*Vᵀ=C := by
  have x := v.recover (C:=Cᵀ) (by rw [← transpose_mul,b,transpose_zero])
  simpa only [transpose_mul,transpose_transpose,← Matrix.mul_assoc] using congrArg Matrix.transpose x

def horiz (A E P : Tall m r ℂ) := P-A*(Eᵀ*P)

theorem horiz_vert (e : Eᵀ*A=1) (D : Sq r ℂ) : horiz A E (A*D)=0 := by
  rw [horiz,← Matrix.mul_assoc Eᵀ,e,Matrix.one_mul,sub_self]

theorem horiz_gauge (e : Eᵀ*A=1) (P : Tall m r ℂ) : Eᵀ*horiz A E P=0 := by
  rw [horiz,Matrix.mul_sub,← Matrix.mul_assoc Eᵀ,e,Matrix.one_mul,sub_self]

theorem horiz_motion (g : Aᵀ*std m ℂ*A=0) (E : Tall m r ℂ) (j : variation A P) :
    variation A (horiz A E P) := by
  rw [variation,horiz,transpose_sub,transpose_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc (Eᵀ*P)ᵀ,Matrix.mul_assoc (Eᵀ*P)ᵀ,← Matrix.mul_assoc (Aᵀ*_),g,Matrix.mul_zero,
    Matrix.zero_mul,sub_zero,sub_zero]
  exact j

theorem horiz_fixes (e : Eᵀ*A=1) (f : Fᵀ*B=1) {C : Sq r ℂ}
    (z : matrix P B K + matrix A Q K + matrix A B C=0) :
    horiz A E P*K=0 := by
  have w := congrArg (fun X => X*F) z
  rw [Matrix.add_mul,Matrix.add_mul,matrix,matrix,matrix,Matrix.mul_assoc (P*K),
      Matrix.mul_assoc (A*K),Matrix.mul_assoc (A*C),back_pair f,Matrix.mul_one,Matrix.mul_one,Matrix.zero_mul] at w
  have d : P*K = A*(-(K*(Qᵀ*F)+C)) := by
    rw [Matrix.mul_neg,Matrix.mul_add,← Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans w)
  rw [horiz,Matrix.sub_mul,Matrix.mul_assoc A,Matrix.mul_assoc Eᵀ,d,← Matrix.mul_assoc Eᵀ,
    e,Matrix.one_mul,sub_self]

theorem speed_fixes (e : Eᵀ*A=1) (f : Fᵀ*B=1) {x : Dir m r}
    (z : speed A B K x=0) :
    horiz A E (x.1.val*A)*K=0 ∧ horiz B F (x.2.1.val*B)*Kᵀ=0 := by
  rw [speed_expand] at z
  refine ⟨horiz_fixes e f z,horiz_fixes (C:=x.2.2ᵀ) (Q:=x.1.val*A) f e ?_⟩
  rw [add_comm (matrix _ A _)]
  simpa only [matrix,transpose_add,transpose_mul,transpose_transpose,transpose_zero,Matrix.mul_assoc]
    using congrArg Matrix.transpose z

end SP03.Series.Flags.Bridge
end
