module
public import SP03.ConstantField
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.Trace.Idempotent

/-! Symplectic bases of the transverse spaces over a field of constants. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Module
variable {m n k : ℕ} {L : Type} [Field L]

abbrev Rect (m n : ℕ) (L : Type) := Matrix (Idx m) (Idx n) L
def dag (A : Rect m n L) := -(std n L*Aᵀ*std m L)
theorem dag_sq (A : Rect m n L) : dag (dag A)=A := by
  simp [dag,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L)]
theorem dag_mul (A : Rect m n L) (B : Rect n k L) : dag (A*B)=dag B*dag A := by
  simp [dag,Matrix.mul_assoc,← Matrix.mul_assoc (std n L) (std n L)]
theorem dag_sharp (A : Mat m L) : dag A=sharp A := rfl

structure Embeds (P : Mat m L) (E : Rect m n L) : Prop where
  small : dag E*E=1
  large : E*dag E=P

theorem trace_projection (P : Mat m L) (s : P*P=P) : P.trace = (P.rank:L) := by
  have e : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin'=P.toLin'
    rw [← toLin'_mul,s]
  rw [← trace_toLin'_eq,LinearMap.trace_eq_finrank_range_of_isIdempotentElem e]
  rw [← finrank_range_mulVecLin]; rfl

theorem dim_complement {H K : ComplexMat m} (j : DualPair H K) :
    (complement H K).rank = 2*(m-H.rank) := by
  have e : sharp K*H*(sharp K*H)=sharp K*H := by
    rw [Matrix.mul_assoc (sharp K) H,← Matrix.mul_assoc H,j.right]
  have r : (sharp K*H).rank=H.rank :=
    le_antisymm (rank_mul_le_right _ _)
      ((show H.rank=(H*(sharp K*H)).rank by rw [← Matrix.mul_assoc,j.right]).le.trans
        (rank_mul_le_right _ _))
  have b := trace_projection _ j.cut.sq
  have i : (sharp H*K).trace = (sharp K*H).trace := by
    rw [← trace_sharp (sharp H*K),sharp_mul,sharp_sharp]
  conv at b => lhs; rw [complement,trace_sub,trace_one,trace_add,i,trace_projection _ e,r]
  simp only [Idx,Fintype.card_sum,Fintype.card_fin] at b
  have k : m+m = (complement H K).rank + (H.rank+H.rank) := by
    exact_mod_cast sub_eq_iff_eq_add.mp b
  omega

set_option maxHeartbeats 600000 in
theorem symplectic_basis [CharZero L] {P : Mat m L} (h : sharp P=P) (e : P*P=P)
    (w : P.rank = 2*n) : ∃ E : Rect m n L, Embeds P E := by
  let W := LinearMap.range P.mulVecLin
  let J := Matrix.J (Fin m) L
  let B := J.toBilin'.restrict W
  have act (x : W) : P *ᵥ x.val = x.val := by
    obtain ⟨_,u,rfl⟩ := x
    change P *ᵥ (u |> P.mulVecLin) = P.mulVecLin u
    exact (mulVec_mulVec u P P).trans (by rw [e]; rfl)
  have skew : Jᵀ= -J := Matrix.J_transpose _ _
  have adj : Pᵀ*J=J*P := by
    have v : Pᵀ*std m L=std m L*P := sharp_self.mpr h
    rwa [std,Matrix.mul_neg,Matrix.neg_mul,neg_inj] at v
  have alt : B.IsAlt := by
    intro x
    change J.toBilin' x.val x.val = 0
    rw [toBilin'_apply']
    apply add_self_eq_zero.mp
    conv => lhs; lhs; rw [dotProduct_mulVec,← mulVec_transpose,skew,neg_mulVec,neg_dotProduct,
      dotProduct_comm]
    exact neg_add_cancel _
  have nd : B.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,LinearMap.ker_eq_bot']
    intro x z
    have k : x.val ᵥ* J=0 := by
      ext i
      let u : Idx m → L := Pi.single i 1
      let v : W := ⟨P *ᵥ u,u,rfl⟩
      have y := congrArg (fun f : W →ₗ[L] L => f v) z
      change J.toBilin' x.val (P *ᵥ u)=0 at y
      rw [toBilin'_apply',mulVec_mulVec,← adj,← mulVec_mulVec,dotProduct_mulVec,
        ← mulVec_transpose,transpose_transpose,act,dotProduct_mulVec,show u=Pi.single i 1 from rfl,dotProduct_single_one] at y
      exact y
    have v := congrArg (· ᵥ* J) k
    rw [vecMul_vecMul,show J*J= -1 from Matrix.J_squared _ _,vecMul_neg,vecMul_one,zero_vecMul,neg_eq_zero] at v
    exact Subtype.ext v
  obtain ⟨l,b,hb⟩ := alt.exists_basis_toMatrix_eq_J nd
  have ln : l=n := by
    have t := finrank_eq_card_basis b
    change finrank L (LinearMap.range P.mulVecLin) = _ at t
    rw [finrank_range_mulVecLin,w,Fintype.card_sum,Fintype.card_fin] at t
    omega
  subst l
  let E : Rect m n L := of fun i j => (b j).val i
  have col (j : Idx n) : E *ᵥ Pi.single j 1 = (b j).val := mulVec_single_one E j
  have g : Eᵀ*J*E=Matrix.J (Fin n) L := by
    ext i j
    have k := congrArg (fun M => M i j) hb
    rw [LinearMap.BilinForm.toMatrix_apply] at k
    change (J.toBilin' (b i).val (b j).val) = _ at k
    rw [toBilin'_apply',← col i,← col j,mulVec_mulVec,dotProduct_mulVec,vecMul_mulVec,
      ← Matrix.mul_assoc,single_one_vecMul,dotProduct_single_one] at k
    exact k
  have f : dag E*E=1 := by
    have k : Eᵀ*std m L*E=std n L := by
      rw [std,std,Matrix.mul_neg,Matrix.neg_mul,g]
    rw [dag,Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Eᵀ,k,std_square,neg_neg]
  have t : P*E=E := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,col,act]
  have d : dag E*P=dag E := by simpa only [dag_mul,dag_sharp,h] using congrArg dag t
  have a : (P-E*dag E)*(P-E*dag E)=P-E*dag E := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,e,← Matrix.mul_assoc,t,Matrix.mul_assoc E,d,
      Matrix.mul_assoc E,← Matrix.mul_assoc (dag E),f,Matrix.one_mul,sub_self,sub_zero]
  have r := trace_projection _ a
  rw [trace_sub,trace_projection _ e,trace_mul_comm,f,trace_one,w] at r
  simp only [Idx,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,
    two_mul,sub_self,eq_comm (a:=(0:L)),Nat.cast_eq_zero] at r
  have i : P-E*dag E=0 := by
    rw [← finrank_range_mulVecLin,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at r
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact r
  exact ⟨E,f,(sub_eq_zero.mp i).symm⟩
end SP03.Series
end
