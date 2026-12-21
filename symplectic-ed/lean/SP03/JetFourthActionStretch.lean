module
public import SP03.JetFourthActionOrth
public import SP03.JetFrameLyapReduction

/-! The varying scale of a triple pole is absorbed into the symmetric
Cayley generator. Only its action on the leading row is used. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore DiagonalLoss
set_option maxHeartbeats 3000000
variable {X Y U H₁ : H} {D V Q R S T W C₂ C₃ C₄ : M} {r : F} {c : ℂ}

theorem symmetric_high (b : low 5 H₁) (h : lie H₁) (s : H₁ᵀ=H₁) :
    ∃ Y P : H, Sp Y ∧ Pᵀ*Y=1 ∧ low 5 (Y-1) ∧ low 5 (P-1) ∧
      low 8 (Y-P-((H₁+H₁)+(H₁+H₁))) := by
  have m : low 5 (-H₁) := by simpa using (low_zero 5).sub b
  have g : (1:ℚ) ≤ 5 := by norm_num
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (b.mono g)
  obtain ⟨K,j,w⟩ := DiagPhase.small_inverse (m.mono g)
  obtain ⟨y,u⟩ := estimate b i v
  obtain ⟨p,t⟩ := estimate m j w
  have d : (-H₁)ᵀ= -H₁ := by rw [transpose_neg,s]
  refine ⟨move H₁ Z,move (-H₁) K,DiagPhase.cayley_sp h i,duality d i j,y,p,?_⟩
  convert (u.sub t).mono (show (8:ℚ) ≤ 5+5 by norm_num) using 1
  abel

def stretchGen (r : F) (C₂ C₃ C₄ : M) : H :=
  (r*parameter^3) • (tangent 2 (((2:ℂ)⁻¹) • C₂) + tangent 3 (((2:ℂ)⁻¹) • C₃) +
    tangent 4 (((2:ℂ)⁻¹) • C₄))

theorem stretch_low (v : OverCoeff c r) (C₂ C₃ C₄ : M) : low 5 (stretchGen r C₂ C₃ C₄) := by
  have g : Lower 0 r := v.1
  have s : Lower 1 parameter := by
    intro i e
    exact HahnSeries.coeff_single_of_ne e.ne
  have t : Lower 3 (parameter^3) := by
    rw [pow_succ,sq,show (3:ℚ)=1+1+1 by norm_num]
    exact (s.mul s).mul s
  have y : low 2 (tangent 2 (((2:ℂ)⁻¹) • C₂) + tangent 3 (((2:ℂ)⁻¹) • C₃) +
      tangent 4 (((2:ℂ)⁻¹) • C₄)) :=
    ((mono_low 2 _).add ((mono_low 3 _).mono (by norm_num))).add
      ((mono_low 4 _).mono (by norm_num))
  intro i j p h
  exact (g.mul t).mul (y i j) p (by linarith)

theorem stretch_lie (r : F) (l : lie C₂) (m : lie C₃) (n : lie C₄) :
    lie (stretchGen r C₂ C₃ C₄) := by
  have e := lie_plus (lie_plus (tangent_lie 2 (half_lie l)) (tangent_lie 3 (half_lie m)))
    (tangent_lie 4 (half_lie n))
  unfold lie at e ⊢
  rw [stretchGen,transpose_smul,← DiagPhase.scalar_right,← DiagPhase.scalar_left,← DiagPhase.scalar_plus,e,DiagPhase.scalar_zero]

theorem stretch_sym (r : F) (l : C₂ᵀ=C₂) (m : C₃ᵀ=C₃) (n : C₄ᵀ=C₄) :
    (stretchGen r C₂ C₃ C₄)ᵀ = stretchGen r C₂ C₃ C₄ := by
  simp only [stretchGen,tangent,transpose_smul,transpose_add,mono_trans,l,m,n]

theorem tang_four (p : ℚ) (C : M) :
    let G := tangent p (((2:ℂ)⁻¹) • C)
    (G+G)+(G+G) = mono p C := by
  dsimp only
  rw [tangent_twice]
  exact tangent_twice p C

theorem stretch_four (r : F) (C₂ C₃ C₄ : M) :
    let G := stretchGen r C₂ C₃ C₄
    (G+G)+(G+G) = (r*parameter^3) • (mono 2 C₂ + mono 3 C₃ + mono 4 C₄) := by
  dsimp only [stretchGen]
  rw [← DiagPhase.scalar_plus,← DiagPhase.scalar_plus,← tang_four 2 C₂,← tang_four 3 C₃,← tang_four 4 C₄]
  congr 1
  abel

def Sees (r : F) (W : M) (X : H) (C : M) :=
  datum C * (X - (r*parameter^3)⁻¹ • datum W) = 0

theorem scalar_cancel {K : Type} [Field K] {a : K} (b : K) (x : Mat 4 K) (l : a ≠ 0) :
    a • (b • (a⁻¹ • x)) = b • x := by rw [smul_comm, smul_inv_smul₀ l]

theorem Sees.prod (v : Sees r W X T) (a : r ≠ 0) (p : ℚ) :
    ((r*parameter^3) • mono p T) * X = mono p (T*W) := by
  have u : r*parameter^3 ≠ 0 := mul_ne_zero a (pow_ne_zero _ nonzero)
  have e (D : M) : mono p D = (HahnSeries.single p (1:ℂ)) • datum D := by
    ext i j : 1
    symm
    change HahnSeries.single p (1:ℂ) * HahnSeries.single 0 (D i j) = _
    rw [HahnSeries.single_mul_single,add_zero,one_mul]
    rfl
  rw [Sees,Matrix.mul_sub,← DiagPhase.scalar_right,sub_eq_zero] at v
  rw [e, e, ← DiagPhase.scalar_left, ← DiagPhase.scalar_left, v, scalar_cancel _ _ u, DiagPhase.put_mul]

theorem fourth_stretch (k : critical U X) (x : low (-3) X) (j : Fourth U D V Q R S)
    (v : OverCoeff c r) (z : c ≠ 0)
    (l : lie C₂) (l' : C₂ᵀ=C₂) (m : lie C₃) (m' : C₃ᵀ=C₃) (n : lie C₄) (n' : C₄ᵀ=C₄)
    (p : Sees r W X C₂) (q : Sees r W X C₃) (u : Sees r W X C₄) :
    ∃ U' X' : H, critical U' X' ∧ low (-3) X' ∧ part (-3) X' = part (-3) X ∧
      Fourth U' D V (Q+C₂*W) (R+C₃*W) (S+C₄*W) := by
  obtain ⟨Y,P,a,b,h,g,e⟩ := symmetric_high (stretch_low v _ _ _) (stretch_lie r l m n)
    (stretch_sym r l' m' n')
  have t := h.mul x
  rw [Matrix.sub_mul,Matrix.one_mul,add_comm] at t
  have w := agree (a:=5) (by norm_num) x t
  have d := e.mul x
  rw [show (8:ℚ)+ -3=5 by norm_num, stretch_four, Matrix.sub_mul,
    DiagPhase.scalar_plus,DiagPhase.scalar_plus,Matrix.add_mul,Matrix.add_mul,p.prod (v.ne z),q.prod (v.ne z),u.prod (v.ne z)] at d
  have i := g.right j.third.second.jet.now.1
  rw [Matrix.sub_mul, Matrix.one_mul] at i
  have f : Fourth (P*U) D V Q R S := by
    rw [Fourth]
    simpa only [sub_add_sub_cancel] using i.add j
  refine ⟨_,_,critical_left k a b,w.1,w.2,?_⟩
  rw [show Y*X+P*(U-X) = P*U+(Y-P)*X by rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
  exact f.shift d

#print axioms fourth_stretch
end SP03.Series.Jet.Action
end
