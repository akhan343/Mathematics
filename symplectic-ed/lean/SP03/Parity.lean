module
public import SP03.RegularOpen

/-! Parity via the antilinear involution U ↦ J conj(U) J. Its fixed
real form in the data space is Zariski dense but contains no symplectic
matrix of positive rank. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Complex
open scoped ComplexOrder
variable {m : ℕ} {U X : ComplexMat m}

def barMat (m : ℕ) : ComplexMat m →+* ComplexMat m := (starRingEnd ℂ).mapMatrix

theorem bar_std (m : ℕ) : barMat m (std m ℂ) = std m ℂ := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [barMat,std_blocks,Matrix.one_apply,apply_ite]

theorem bar_tr (X : ComplexMat m) : (barMat m X)ᵀ = barMat m Xᵀ := rfl

theorem bar_bar (X : ComplexMat m) : barMat m (barMat m X) = X := by
  ext i j; simp [barMat]

def twist (X : ComplexMat m) := std m ℂ * barMat m X * std m ℂ

theorem sandwich (X : ComplexMat m) :
    std m ℂ * (std m ℂ * X * std m ℂ) * std m ℂ = X := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,std_square,neg_mul,one_mul,
    Matrix.mul_assoc,std_square,mul_neg,mul_one,neg_neg]

theorem twist_twice (X : ComplexMat m) : twist (twist X) = X := by
  simp only [twist,map_mul,bar_std,bar_bar,sandwich]

theorem twist_sp (sp : Sp X) : Sp (twist X) := by
  have e := congrArg (barMat m) (show Xᵀ * std m ℂ * X = std m ℂ from sp)
  rw [map_mul,map_mul,bar_std,← bar_tr] at e
  rw [Sp,twist,transpose_mul,transpose_mul,std_transpose,mul_neg,neg_mul_neg,
    ← Matrix.mul_assoc (std m ℂ) _ (std m ℂ)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (std m ℂ) (std m ℂ),std_square,mul_neg,mul_one,
    neg_mul,neg_mul,Matrix.mul_assoc (std m ℂ) _ (std m ℂ),
    Matrix.mul_assoc (std m ℂ) _ (barMat m X),e,std_square,neg_mul,one_mul,neg_neg]

theorem twist_critical (c : critical U X) : critical (twist U) (twist X) := by
  obtain ⟨sp,K,⟨sk,e⟩,_⟩ := normal_iff.mp c
  apply from_normal (twist_sp sp) (K:=-twist K)
  · simp only [skew,twist,transpose_neg,transpose_mul,std_transpose,bar_tr,
      show Kᵀ = _ from sk,map_neg,mul_neg,neg_mul,neg_neg,Matrix.mul_assoc]
  · rw [e,twist,map_add,map_mul,map_mul,bar_std,Matrix.mul_add,Matrix.add_mul]
    change twist X + _ = _
    congr 1
    rw [twist,twist,mul_neg,Matrix.mul_assoc _ _ (_ * barMat m K * _)]
    simp only [← Matrix.mul_assoc,std_square,neg_mul,one_mul,neg_neg]
    rw [Matrix.mul_assoc (barMat m X) (std m ℂ) (std m ℂ),std_square,mul_neg,mul_one]
    simp

theorem twist_ne (hm : 0 < m) (sp : Sp X) : twist X ≠ X := by
  intro e
  have b : barMat m X = std m ℂ * X * std m ℂ := by
    conv => rhs; rw [← e]
    exact (sandwich _).symm
  have t : Xᴴ * X = -1 := by
    change (barMat m X)ᵀ * X = _
    rw [b,transpose_mul,transpose_mul,std_transpose,mul_neg,neg_mul_neg,
      Matrix.mul_assoc,show Xᵀ * std m ℂ * X = _ from sp,std_square]
  let i : Idx m := .inl ⟨0,hm⟩
  have h := (posSemidef_conjTranspose_mul_self X).diag_nonneg (i:=i)
  rw [t,Matrix.neg_apply,Matrix.one_apply_eq,Complex.le_def] at h
  norm_num at h

def fixedLine (U : ComplexMat m) (t : ℂ) :=
  ((1+I*t)/2) • U + ((1-I*t)/2) • twist U

theorem line_fixed (U : ComplexMat m) (t : ℝ) : twist (fixedLine U t) = fixedLine U t := by
  have sm (c : ℂ) (M : ComplexMat m) : barMat m (c • M) = (starRingEnd ℂ c) • barMat m M := by
    ext i j
    simp [barMat]
  have e (A B : ComplexMat m) (a b : ℂ) : twist (a • A + b • B) =
      (starRingEnd ℂ a) • twist A + (starRingEnd ℂ b) • twist B := by
    simp only [twist,map_add,sm,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [fixedLine,e,twist_twice]
  simp [sub_eq_add_neg,add_comm,map_ofNat]

theorem fixed_dense (p : MvPolynomial (Entry m) ℂ) (U : ComplexMat m)
    (hu : MvPolynomial.eval (flat U) p ≠ 0) :
    ∃ V : ComplexMat m, twist V = V ∧ MvPolynomial.eval (flat V) p ≠ 0 := by
  let q (i : Entry m) : Polynomial ℂ :=
    Polynomial.C (flat U i/2 + flat (twist U) i/2) +
      Polynomial.C (I*flat U i/2 - I*flat (twist U) i/2) * Polynomial.X
  let g := MvPolynomial.aeval q p
  have ev (t : ℂ) : g.eval t = MvPolynomial.eval (flat (fixedLine U t)) p := by
    unfold g
    clear hu g
    induction p using MvPolynomial.induction_on with
    | C c => simp [Polynomial.algebraMap_eq]
    | add a b ha hb => simp only [map_add,Polynomial.eval_add,ha,hb]
    | mul_X a i ha =>
      rw [map_mul,MvPolynomial.aeval_X,Polynomial.eval_mul,ha,map_mul,MvPolynomial.eval_X]
      congr 1
      simp [q,fixedLine,flat,Matrix.smul_apply]
      ring
  have e : fixedLine U (-I) = U := by
    simp [fixedLine,Complex.I_mul_I,show (1+1:ℂ)=2 by norm_num]
  have ne : g ≠ 0 := by
    intro z
    apply hu
    rw [← e,← ev,z,Polynomial.eval_zero]
  obtain ⟨t,⟨a,rfl⟩,h⟩ := (Set.infinite_range_of_injective Complex.ofReal_injective).exists_notMem_finite
    (Polynomial.finite_setOfPred_isRoot ne)
  exact ⟨_,line_fixed U a,by rw [← ev];exact h⟩

theorem even_involution {n : ℕ} (f : Fin n → Fin n) (inv : Function.Involutive f)
    (free : ∀ i, f i ≠ i) : Even n := by
  let p (i : Fin n) := i < f i
  classical
  have h : (Finset.univ.filter p).card = (Finset.univ.filter fun i => ¬p i).card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi
      have t := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        unfold p;rw [inv i]; exact not_lt.mpr (le_of_lt t)⟩
    · exact fun _ _ _ _ e => inv.injective e
    · intro j hj
      have a : f j < j := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) (free j)
      refine ⟨f j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,inv j⟩
      unfold p
      rwa [inv j]
  have t := Finset.card_filter_add_card_filter_not (s:=Finset.univ) p
  rw [← h,Finset.card_univ,Fintype.card_fin] at t
  exact ⟨_,t.symm⟩

theorem degree_even (hm : 0 < m) : Even (edDegree m) := by
  obtain ⟨p,⟨U,hu⟩,count⟩ := degree_spec m
  obtain ⟨V,hv,q⟩ := fixed_dense p U hu
  obtain ⟨b⟩ := count V q
  let t (x : {X // critical V X}) : {X // critical V X} :=
    ⟨twist x.val, by simpa only [hv] using twist_critical x.property⟩
  apply even_involution (fun i => b (t (b.symm i)))
  · intro i
    dsimp only
    rw [b.symm_apply_apply,show t (t (b.symm i)) = b.symm i from
      Subtype.ext (twist_twice _),b.apply_symm_apply]
  · intro i e
    have h := b.injective (e.trans (b.apply_symm_apply i).symm)
    exact twist_ne hm (b.symm i).property.1 (congrArg Subtype.val h)

end SP03
end
