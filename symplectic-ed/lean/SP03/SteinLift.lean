module
public import SP03.SteinParameters

/-! Lifting independent normalized parameters to independent original data. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable (δ : Derivation ℚ ℂ ℂ)
theorem kill_i : δ Complex.I = 0 := by
  have t := congrArg δ Complex.I_mul_I
  rw [Derivation.leibniz,map_neg,δ.map_one_eq_zero,neg_zero,add_self_eq_zero,
    smul_eq_mul,mul_eq_zero] at t
  exact t.resolve_left Complex.I_ne_zero

theorem kill_p : md δ (P m)=0 := by
  ext i j
  cases i <;> cases j <;>
    simp [md,P,rot,Q,Matrix.one_apply,apply_ite δ,δ.map_one_eq_zero,
      kill_i]

theorem kill_n : md δ (N m)=0 := by
  have t := congrArg (md δ) (PN (m:=m))
  have h : md δ (1 : ComplexMat m)=0 := by
    ext; simp [md,Matrix.one_apply,apply_ite δ,δ.map_one_eq_zero]
  rw [md_mul,kill_p,Matrix.zero_mul,zero_add,h] at t
  rw [← Matrix.one_mul (md δ (N m)),← NP,Matrix.mul_assoc,t,Matrix.mul_zero]

theorem deriv_original (X : ComplexMat m) : md δ (original X)=original (md δ X) := by
  rw [original,md_mul,md_mul,kill_p,kill_n,Matrix.zero_mul,zero_add,Matrix.mul_zero,
    add_zero,original]

theorem deriv_blocks (a b c d : Sq m) :
    md δ (fromBlocks a b c d)=fromBlocks (a.map δ) (b.map δ) (c.map δ) (d.map δ) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem deriv_product (a b : Sq m) :
    (a*b).map δ=a.map δ*b+a*b.map δ := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,Derivation.leibniz,
    Matrix.add_apply,smul_eq_mul,Finset.sum_add_distrib]
  simp only [add_comm,_root_.mul_comm]

theorem derive_left {a x p y : Sq m} (h : IsUnit a.det) (u : a.map δ=p)
    (w : x.map δ=pᵀ*(a⁻¹ᵀ*x)+aᵀ*y) : (a⁻¹ᵀ*x).map δ=y := by
  have t := congrArg (fun M => M.map δ) (show aᵀ*(a⁻¹ᵀ*x)=x from
    by rw [← Matrix.mul_assoc,mul_it h,Matrix.one_mul])
  rw [deriv_product,Matrix.transpose_map,u,w,add_right_inj] at t
  have r := congrArg (a⁻¹ᵀ * ·) t
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,it_mul h,Matrix.one_mul,Matrix.one_mul] at r

def lifted (a b c d : Sq m) := original (fromBlocks a (a*b) (a⁻¹ᵀ*c) (a⁻¹ᵀ*d))

variable {a b c d : Sq m}

theorem lift_direction (h : IsUnit a.det) (v : Vary a b c d) (p q r s : Sq m) :
    ∃ δ : Derivation ℚ ℂ ℂ,
      md δ (lifted a b c d) = original (fromBlocks p q r s) := by
  obtain ⟨e,u,w,x,y⟩ := v p (a⁻¹*(q-p*b)) (pᵀ*(a⁻¹ᵀ*c)+aᵀ*r) (pᵀ*(a⁻¹ᵀ*d)+aᵀ*s)
  refine ⟨e,?_⟩
  rw [lifted,deriv_original,deriv_blocks,derive_left e h u x,derive_left e h u y,deriv_product,
    u,w,← Matrix.mul_assoc,mul_nonsing_inv _ h,Matrix.one_mul,add_sub_cancel]

theorem lift_independent (h : IsUnit a.det) (v : Vary a b c d) :
    AlgebraicIndependent ℚ (flat (lifted a b c d)) := by
  apply Series.free_independent
  intro w
  let Z := split (matrixOf (m:=m) w)
  obtain ⟨e,t⟩ := lift_direction h v Z.toBlocks₁₁ Z.toBlocks₁₂ Z.toBlocks₂₁ Z.toBlocks₂₂
  rw [fromBlocks_toBlocks,show original Z=matrixOf w from original_split _] at t
  exact ⟨e,fun i => congrArg (fun M => M i.1 i.2) t⟩

theorem lift_blocks (h : IsUnit a.det) :
    bBlock (lifted a b c d)=b ∧ cBlock (lifted a b c d)=c ∧ dBlock (lifted a b c d)=d := by
  simp only [bBlock,cBlock,dBlock,leftBlock,lifted,split_original,toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,← Matrix.mul_assoc,
    nonsing_inv_mul _ h,mul_it h,Matrix.one_mul,and_self]

theorem realize (x : Independent b c d) :
    ∃ U : ComplexMat m, AlgebraicIndependent ℚ (flat U) ∧
      bBlock U=b ∧ cBlock U=c ∧ dBlock U=d := by
  obtain ⟨A,h,v⟩ := auxiliary x
  exact ⟨_,lift_independent h v,lift_blocks h⟩

theorem degree (x : Independent b c d) : Nonempty (Fiber b c d ≃ Fin (edDegree m)) := by
  obtain ⟨U,u,rfl,rfl,rfl⟩ := realize x
  exact fiber_count u

theorem degree_iff (x : Independent b c d) (n : ℕ) :
    GenericCount m n ↔ Nat.card (Fiber b c d)=n := by
  obtain ⟨e⟩ := degree x
  rw [Nat.card_congr e,Nat.card_fin,generic_iff_degree]

end SP03.Stein
