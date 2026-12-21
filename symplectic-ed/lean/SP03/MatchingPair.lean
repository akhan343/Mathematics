module
public import SP03.MatchingSigns

/-! Eight distinct regular mixed solutions for every independent diagonal datum. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

abbrev PairMat := ComplexMat 2
def a (X : PairMat) := X (.inl 0) (.inl 1)
def b (X : PairMat) := X (.inl 1) (.inl 0)
def c (X : PairMat) := X (.inl 0) (.inr 1)

theorem disjoint_sum {ι κ T : Type} {f : ι → T} {g : κ → T}
    (u : Function.Injective f) (v : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (u e)
  · exact (h i j e).elim
  · exact (h j i e.symm).elim
  · exact congrArg Sum.inr (v e)

theorem act_inj {P Q : ComplexMat m} (p : Rigid P) (q : Rigid Q) :
    Function.Injective (act P Q) := by
  intro X Y e
  rw [← undo p q X,e,undo p q]

variable {d : Param}
theorem symmetric_pair (h : AlgebraicIndependent ℚ d) :
    ∃ X : Bool → PairMat, Function.Injective X ∧
      ∀ i, Good d (X i) ∧ Mobile (X i) ∧ a (X i)≠0 ∧ c (X i)=0 ∧ b (X i)=a (X i) := by
  obtain ⟨p,q,s,u,v,w,t,g⟩ := coupled h
  let A := seed p q s
  let B := act sign sign A
  have y : a B= -s ∧ b B= -s ∧ c B=0 := by simp [B,A,a,b,c,act,sign,vec,seed]
  have k : A ≠ B := by
    intro e
    have r : s = -s := (show s=a A from rfl).trans ((congrArg a e).trans y.1)
    exact w (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp r))
  have f : Mobile A := seed_mobile u v t
  refine ⟨fun i => if i then B else A,?_,?_⟩
  · intro i j e
    cases i <;> cases j <;> simp [k,Ne.symm k] at e ⊢
  · rintro (_|_)
    · exact ⟨g,f,w,rfl,rfl⟩
    · exact ⟨preserve sign_rigid sign_rigid (sign_diag d) g,sign_mobile f,
        y.1.trans_ne (neg_ne_zero.mpr w),y.2.2,y.2.1.trans y.1.symm⟩

abbrev Four := Bool ⊕ Bool
abbrev Eight := Four ⊕ Four

theorem direct_pairs (h : AlgebraicIndependent ℚ d) :
    ∃ X : Four → PairMat, Function.Injective X ∧
      ∀ i, Good d (X i) ∧ Mobile (X i) ∧ a (X i)≠0 ∧ c (X i)=0 := by
  obtain ⟨X,u,f⟩ := symmetric_pair h
  obtain ⟨Y,v,g⟩ := symmetric_pair (independent_neg h)
  let Z := act sign 1 ∘ Y
  have z (i) : a (Z i)=a (Y i) ∧ b (Z i)= -b (Y i) ∧ c (Z i)=c (Y i) := by
    simp [Z,a,b,c,act,sign,vec]
  refine ⟨Sum.elim X Z,disjoint_sum u ((act_inj sign_rigid (rigid_one _)).comp v) ?_,?_⟩
  · intro i j e
    have t := (f i).2.2.2.2
    rw [e,(z j).2.1,(z j).1,(g j).2.2.2.2] at t
    exact (g j).2.2.1 (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp t.symm))
  · rintro (i|i)
    · exact ⟨(f i).1,(f i).2.1,(f i).2.2.1,(f i).2.2.2.1⟩
    · have l := neg_diag (negSecond d)
      rw [neg_twice] at l
      exact ⟨preserve sign_rigid (rigid_one _) l (g i).1,neg_mobile (g i).2.1,
        (z i).1.trans_ne (g i).2.2.1,(z i).2.2.trans (g i).2.2.2.1⟩

theorem pairs (h : AlgebraicIndependent ℚ d) :
    ∃ X : Eight → PairMat, Function.Injective X ∧
      ∀ i, Good d (X i) ∧ Mobile (X i) ∧ (a (X i)≠0 ∨ c (X i)≠0) := by
  obtain ⟨X,u,f⟩ := direct_pairs h
  obtain ⟨Y,v,g⟩ := direct_pairs (independent_turn h)
  let Z := act turn turn ∘ Y
  have z (i) : c (Z i)= -a (Y i) := by
    simp [Z,c,a,act,turn,Matrix.mul_apply,Fin.sum_univ_two]
  have k (i) : c (Z i)≠0 := (z i).trans_ne (neg_ne_zero.mpr (g i).2.2.1)
  refine ⟨Sum.elim X Z,disjoint_sum u ((act_inj turn_rigid turn_rigid).comp v) ?_,?_⟩
  · intro i j e
    exact k j ((congrArg c e.symm).trans (f i).2.2.2)
  · rintro (i|i)
    · exact ⟨(f i).1,(f i).2.1,.inl (f i).2.2.1⟩
    · have l := turn_diag (turnSecond d)
      rw [turn_twice] at l
      exact ⟨preserve turn_rigid turn_rigid l (g i).1,turn_mobile (g i).2.1,.inr (k i)⟩

end SP03.Matching
