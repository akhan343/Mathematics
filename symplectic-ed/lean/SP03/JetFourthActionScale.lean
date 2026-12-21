module
public import SP03.JetFourthActionStretch

/-! Pole orders and the quadratic correction to the first visible
row of the normalized triple pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore DiagonalLoss HahnSeries
set_option maxHeartbeats 3000000
variable {X Z G U : H} {D V W Q R S E C C₂ C₃ C₄ : M} {r : F} {c : ℂ}

def triple (r : F) (Z G : H) := (r*parameter^3)⁻¹ • Z + parameter⁻¹ • G

theorem triple_order (v : OverCoeff c r) (z : c ≠ 0) (j : Second Z W 0 E) (g : low 0 G) :
    low (-3) (triple r Z G) ∧ part (-3) (triple r Z G) = c⁻¹ • W := by
  have a : parameter⁻¹ = HahnSeries.single (-1:ℚ) (1:ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    simp [parameter,single_mul_single]
  have b : (r*parameter^3)⁻¹ = HahnSeries.single (-3:ℚ) (1:ℂ) * r⁻¹ := by
    rw [_root_.mul_inv_rev, ← inv_pow, a, pow_succ, sq, single_mul_single, single_mul_single]
    norm_num
  have t (i l : Idx 4) (p : ℚ) (u : p ≤ -3) :
      (triple r Z G i l).coeff p = (r⁻¹ * Z i l).coeff (p- -3) := by
    change ((r*parameter^3)⁻¹ * Z i l + parameter⁻¹ * G i l).coeff p = _
    rw [a,b,mul_assoc,coeff_add,coeff_single_mul,coeff_single_mul,
      g i l _ (by linarith),mul_zero,add_zero,one_mul]
  constructor
  · intro i l p u
    rw [t i l p u.le]
    exact Lower.mul (show Lower 0 r⁻¹ from (v.inv z).1)
      (show Lower 0 (Z i l) from j.jet.now.1 i l) _ (by linarith)
  ext i l
  change (triple r Z G i l).coeff (-3) = c⁻¹ * W i l
  rw [t i l _ le_rfl, sub_self, ← j.jet.now.2]
  exact ((v.inv z).mul (show OverCoeff _ (Z i l) from ⟨j.jet.now.1 i l,rfl⟩)).2

theorem see_head (n : r ≠ 0) (p : ℚ) (m : datum C * G = 0) :
    ((r*parameter^3) • mono p C) * triple r Z G = mono p C * Z := by
  have u : r*parameter^3 ≠ 0 := mul_ne_zero n (pow_ne_zero _ nonzero)
  have w : mono p C * G = 0 := by
    have e : mono p C = (HahnSeries.single p (1:ℂ)) • datum C := by
      ext i j : 1
      symm
      change HahnSeries.single p (1:ℂ) * HahnSeries.single 0 (C i j) = _
      rw [HahnSeries.single_mul_single,add_zero,one_mul]
      rfl
    rw [e, ← DiagPhase.scalar_left,m,DiagPhase.scalar_zero]
  rw [triple, ← DiagPhase.scalar_left, Matrix.mul_add, ← DiagPhase.scalar_right,
    ← DiagPhase.scalar_right, w, DiagPhase.scalar_zero,add_zero]
  exact (smul_inv_smul₀ u (mono p C * Z))

theorem shifted_two (z : Second Z W 0 E) (C : M) :
    low 5 (mono 2 C * Z - (mono 2 (C*W) + mono 4 (C*E))) := by
  have a := (mono_low 2 C).mul z
  rw [show (2:ℚ)+3=5 by norm_num, mono_null,add_zero,
    show datum W = mono 0 W from rfl, Matrix.mul_sub,Matrix.mul_add,
    mono_prod, mono_prod, add_zero, show (2:ℚ)+2=4 by norm_num] at a
  exact a

theorem shifted_more (z : Second Z W 0 E) (C : M) {p : ℚ} (u : 3 ≤ p) :
    low 5 (mono p C * Z - mono p (C*W)) := by
  have a := (mono_low p C).mul z.jet
  rw [mono_null, add_zero, show datum W = mono 0 W from rfl, Matrix.mul_sub,
    mono_prod, add_zero] at a
  exact a.mono (by linarith)

theorem adjusted_stretch
    (v : OverCoeff c r) (z : c ≠ 0) (a : Second Z W 0 E) (g : low 0 G)
    (k : critical U (triple r Z G)) (j : Fourth U D V Q R S)
    (l : lie C₂) (l' : C₂ᵀ=C₂) (m : lie C₃) (m' : C₃ᵀ=C₃) (n : lie C₄) (n' : C₄ᵀ=C₄)
    (p : datum C₂ * G = 0) (q : datum C₃ * G = 0) (u : datum C₄ * G = 0) :
    ∃ U' X' : H, critical U' X' ∧ low (-3) X' ∧ part (-3) X' = c⁻¹ • W ∧
      Fourth U' D V (Q+C₂*W) (R+C₃*W) (S+(C₂*E+C₄*W)) := by
  obtain ⟨x,b₀⟩ := triple_order v z a g
  obtain ⟨Y,P,k₀,b,h,h₀,e⟩ := symmetric_high (stretch_low v _ _ _) (stretch_lie r l m n)
    (stretch_sym r l' m' n')
  have t := h.mul x
  rw [Matrix.sub_mul,Matrix.one_mul,add_comm] at t
  have w := agree (a:=5) (by norm_num) x t
  have d := e.mul x
  rw [show (8:ℚ)+ -3=5 by norm_num, stretch_four, Matrix.sub_mul,
    DiagPhase.scalar_plus,DiagPhase.scalar_plus,Matrix.add_mul,Matrix.add_mul,
    see_head (v.ne z) _ p, see_head (v.ne z) _ q, see_head (v.ne z) _ u] at d
  have t₂ := shifted_two a C₂
  have t₃ := shifted_more a C₃ (p:=3) le_rfl
  have t₄ := shifted_more a C₄ (p:=4) (by norm_num)
  have v₁ : low 5 ((Y-P)*triple r Z G -
      (mono 2 (C₂*W) + mono 3 (C₃*W) + mono 4 (C₂*E+C₄*W))) := by
    rw [mono_plus]
    convert ((d.add t₂).add t₃).add t₄ using 1
    abel
  have i := h₀.right j.third.second.jet.now.1
  rw [Matrix.sub_mul, Matrix.one_mul] at i
  have f : Fourth (P*U) D V Q R S := by
    rw [Fourth]
    simpa only [sub_add_sub_cancel] using i.add j
  refine ⟨_,_,critical_left k k₀ b,w.1,w.2.trans b₀,?_⟩
  rw [show Y*triple r Z G + P*(U-triple r Z G) = P*U+(Y-P)*triple r Z G by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
  exact f.shift v₁

#print axioms adjusted_stretch

end SP03.Series.Jet.Action
end
