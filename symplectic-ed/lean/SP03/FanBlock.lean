module
public import SP03.FanTransport

/-! Extend both orthogonal symplectic changes by the identity on the complement. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

variable {m n l r : ℕ}

def glue (a : Idx m → ℂ) (b : Idx n → ℂ) :=
  Sum.elim a b ∘ (mergeIdx m n).symm

theorem diag_glue (a : Idx m → ℂ) (b : Idx n → ℂ) :
    diagonal (glue a b) = block (diagonal a) (diagonal b) := by
  rw [diag_split]
  have h : glue a b ∘ left m n = a := by funext i; simp [glue,left]
  have k : glue a b ∘ Matching.right m n = b := by funext i; simp [glue,Matching.right]
  rw [h,k]

theorem field_block (f : ℂ ≃+* ℂ) (X : ComplexMat m) (Y : ComplexMat n) :
    (block X Y).map f=block (X.map f) (Y.map f) := by
  ext i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  rw [Matrix.map_apply,block_apply,block_apply]
  cases i <;> cases j <;> simp

theorem pick (T : Line r) {a : Data r} {b : Idx n → ℂ}
    (u : AlgebraicIndependent ℚ (Sum.elim a b)) (s : Supply n l) :
    ∃ X : ComplexMat (r+1), Plain X ∧ ∃ Y : Fin l → ComplexMat n, Function.Injective Y ∧
      ∀ i, Good (glue a b) (block X (Y i)) := by
  obtain ⟨a',b',X,Y,v,p,y,g⟩ := promote T s
  obtain ⟨f,t⟩ := Series.conjugate v u
  have e (i) : f (glue a' b' i)=glue a b i := t _
  refine ⟨X.map f,?_,fun i => (Y i).map f,?_,fun i => ?_⟩
  · intro j
    obtain ⟨h,k,r,l⟩ := p j
    simp only [Matrix.map_apply,h,k,r,l,map_zero,map_ne_zero_iff _ f.injective,
      ne_eq,not_false_eq_true,and_self]
  · exact (show Function.Injective (fun A : ComplexMat n => A.map f) from
      Matrix.map_injective f.injective).comp y
  rw [← field_block]
  apply transfer f e
  rw [Good,diag_glue]
  exact g i

theorem rigid_block {X : ComplexMat m} (h : Rigid X) (n : ℕ) :
    Rigid (block X (1 : ComplexMat n)) := by
  refine ⟨?_,?_,?_⟩
  · rw [block_tr,block_mul,h.orth,transpose_one,Matrix.one_mul,block,fromBlocks_one,map_one]
  · rw [Sp,← block_std,block_tr,block_mul,block_mul,show Xᵀ*std m ℂ*X=_ from h.sp,
      transpose_one,Matrix.one_mul,Matrix.mul_one]
  · intro δ
    rw [block_md,h.rigid,(rigid_one n).rigid,block,fromBlocks_zero,map_zero]

theorem extend_action (P Q X : ComplexMat m) (Y : ComplexMat n) :
    act (block P 1) (block Q 1) (block X Y) = block (act P Q X) Y := by
  rw [act,block_tr,block_mul,block_mul,Matrix.one_mul,transpose_one,Matrix.mul_one,act]

theorem get {a : Data r} {b : Idx n → ℂ} (k u v : Mask r) {X : ComplexMat (r+1)} {Y : ComplexMat n}
    (h : Good (glue (request k u v a) b) (block X Y)) :
    Good (glue a b) (block (image k u v X) Y) := by
  rw [image,← extend_action]
  refine preserve (rigid_block (rot_rigid _ _) _) (rigid_block (rot_rigid _ _) _) ?_ h
  rw [diag_glue,diag_glue,extend_action,return_diag]

theorem free_request {a : Data r} {b : Idx n → ℂ} (u : AlgebraicIndependent ℚ (Sum.elim a b))
    (k i j : Mask r) : AlgebraicIndependent ℚ (Sum.elim (request k i j a) b) := by
  apply dense_data u
  intro δ e
  have g (u : Mask r) (s) := left_ne_zero_of_mul_eq_one (coeff_sq k u s)
  rintro (s|s)
  · have w : δ (request k i j a (perm k s))=0 := e (.inl (perm k s))
    simpa [request,perm_inv,Derivation.leibniz,fixed_sign,g] using w
  · exact e (.inr s)

end SP03.Fan
