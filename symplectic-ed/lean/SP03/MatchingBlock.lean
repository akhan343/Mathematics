module
public import SP03.CrossPencil

/-! Gluing regular symplectic critical points.
An invertible shift supported in the first block suffices. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

def split (m n : ℕ) := (reindexRingEquiv ℂ (mergeIdx m n)).symm
theorem split_block (P : ComplexMat m) (Q : ComplexMat n) :
    split m n (block P Q) = fromBlocks P 0 0 Q :=
  (reindexRingEquiv ℂ _).symm_apply_apply _

theorem split_tr (H : ComplexMat (m+n)) : split m n Hᵀ = (split m n H)ᵀ := rfl

variable {U X : ComplexMat m} {V Y : ComplexMat n}
theorem block_kernel (D : Derivation ℚ ℂ ℂ) (K : ComplexMat m)
    (w : K * (md D U)ᵀ = 1) (k : md D K=0) (x : md D X=0)
    (v : md D V=0) (y : md D Y=0) (sy : Sp Y)
    (r : Function.Injective (linOp U X)) (s : Function.Injective (linOp V Y)) :
    Function.Injective (linOp (block U V) (block X Y)) := by
  rw [injective_iff_map_eq_zero]
  intro H h
  have a := null_tangent h
  let A := (split m n H).toBlocks₁₂
  let B := (split m n H).toBlocks₂₁
  let P := (split m n H).toBlocks₁₁
  let Q := (split m n H).toBlocks₂₂
  have hh : split m n H = fromBlocks P A B Q := (fromBlocks_toBlocks _).symm
  have z : fromBlocks (0 : ComplexMat m) (0 : Rect m n) 0 (0 : ComplexMat n) = 0 :=
    fromBlocks_zero
  change linMat _ _ _ = 0 at h
  have t := congrArg (split m n) a
  have j := congrArg (split m n) h
  simp only [linMat,altPart,normalPart,symPart,← block_std m n,map_add,map_neg,neg_zero,
    map_mul,split_tr,split_block,hh,fromBlocks_transpose,fromBlocks_multiply,transpose_zero,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,fromBlocks_add,sub_eq_add_neg,
    fromBlocks_neg,map_zero,← z,fromBlocks_inj] at t j
  have p : linOp U X P=0 := by
    change linMat _ _ _ = 0
    simpa only [linMat,altPart,normalPart,symPart,sub_eq_add_neg] using j.1
  have q : linOp V Y Q=0 := by
    change linMat _ _ _ = 0
    simpa only [linMat,altPart,normalPart,symPart,sub_eq_add_neg] using j.2.2.2
  have l : B=opposite X Y A := by
    have b : Aᵀ * std m ℂ * X + Yᵀ * std n ℂ * B = 0 := t.2.2.1
    have e := congrArg (fun M : Rect n m => Y * std n ℂ * M) b
    rw [Matrix.mul_add,← Matrix.mul_assoc (Y * _) _ B,← Matrix.mul_assoc (Y * _) Yᵀ,
      sp_reverse sy,std_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_zero,
      ← sub_eq_add_neg,sub_eq_zero] at e
    simpa only [opposite,Matrix.mul_assoc] using e.symm
  have b : border U X V Y A B=0 := by
    have e := j.2.1
    rw [t.2.1,zero_add] at e
    simpa only [border,sub_eq_add_neg] using e
  rw [l] at b
  have u : A=0 := by
    apply cross_injective U X V Y D K w k x v y
    rw [map_zero]
    change -(K * border U X V Y A (opposite X Y A) * std n ℂ) = 0
    rw [b,Matrix.mul_zero,Matrix.zero_mul,neg_zero]
  apply (split m n).injective
  rw [hh,show P=0 from r (p.trans (map_zero _).symm),show Q=0 from s (q.trans (map_zero _).symm),
    l,u,opposite,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,z,map_zero]

def Good (d : Idx m → ℂ) (X : ComplexMat m) : Prop :=
  critical (diagonal d) X ∧ Function.Injective (linOp (diagonal d) X)

def Mobile (X : ComplexMat m) : Prop :=
  ∃ w : Idx m → ℂ, (∀ i, w i ≠ 0) ∧ skew ((diagonal w)ᵀ * X * std m ℂ) ∧
    ∀ D : Derivation ℚ ℂ ℂ, md D X=0 → ∀ i, D (w i)=0

theorem fixed (c : critical U X) (r : Function.Injective (linOp U X))
    {D : Derivation ℚ ℂ ℂ} (s : skew ((md D U)ᵀ * X * std m ℂ)) : md D X=0 := by
  have a := deriv_skew _ D (polynomial_system.mp c).2
  rw [deriv_residual,symPart,transpose_add,show ((md D U)ᵀ * X * std m ℂ)ᵀ = _ from s] at a
  apply r
  rw [map_zero]
  change linMat _ _ _ = 0
  rw [linMat,deriv_alt c.1,zero_add,symPart]
  convert a using 1
  abel

theorem md_diag (D : Derivation ℚ ℂ ℂ) (d : Idx m → ℂ) :
    md D (diagonal d) = diagonal (D ∘ d) := by
  ext i j
  by_cases h : i=j <;> simp [md,h]

def left (m n : ℕ) (i : Idx m) := mergeIdx m n (.inl i)
def right (m n : ℕ) (i : Idx n) := mergeIdx m n (.inr i)

theorem diag_split (d : Idx (m+n) → ℂ) :
    diagonal d = block (diagonal (d ∘ left m n)) (diagonal (d ∘ right m n)) := by
  ext i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  rw [block_apply]
  cases i <;> cases j <;> simp [Matrix.diagonal_apply,left,right]

theorem join {d : Idx (m+n) → ℂ} (a : AlgebraicIndependent ℚ d)
    (g : Good (d ∘ left m n) X) (h : Good (d ∘ right m n) Y) (b : Mobile X) :
    Good d (block X Y) := by
  obtain ⟨w,t,l,f⟩ := b
  obtain ⟨D,e⟩ := independent_free a ((Sum.elim w 0) ∘ (mergeIdx m n).symm)
  have p : md D (diagonal (d ∘ left m n))=diagonal w := by
    rw [md_diag]
    congr 1
    ext i
    simp [left,e]
  have q : md D (diagonal (d ∘ right m n))=0 := by
    rw [md_diag]
    ext i j
    simp [Matrix.diagonal_apply,right,e]
  have x := fixed g.1 g.2 (D:=D) (by rwa [p])
  have y := fixed h.1 h.2 (D:=D) (by simp [q,skew])
  rw [Good,diag_split d]
  refine ⟨block_critical g.1 h.1,block_kernel D (diagonal fun i => (w i)⁻¹)
    ?_ ?_ x q y h.1.1 g.2 h.2⟩
  · rw [p,diagonal_transpose,diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j <;> simp [h,t,Matrix.one_apply]
  · rw [md_diag]
    have k (i) : D (w i)⁻¹=0 := by
      have h := congrArg D (mul_inv_cancel₀ (t i))
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,f D x,mul_zero,add_zero,
        Derivation.map_one_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (t i)
    ext i j
    simp [Matrix.diagonal_apply,k]

end SP03.Matching
