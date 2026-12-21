module
public import SP03.JetFourthActionFormula
public import SP03.JetFourthActionClear
public import SP03.JetFourthActionStretch
public import SP03.JetThirdActionFrame

/-! The fourth-order normal equations in the moving block frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.Fourth
open Matrix Jet.Action
set_option maxHeartbeats 3800000
variable {L R D : ComplexMat 4} {P T Q E S Y A B₁ A₂ B₂ A₃ B₃ A₄ B₄ : JetFrame.M ℂ}
    {v₂ v₃ v₄ : B ℂ} {r : F} {c b : ℂ}

def good (L : ComplexMat 4) (A : JetFrame.M ℂ) :=
  lie (data L L A) ∧ skew (data L L A)

theorem cross_two (f : DiagPole.Frame L R DiagPole.e) (A B T : JetFrame.M ℂ) :
    cross2 (data L L A) (data R R B) (data L R T) = data L R (extra2 A B T) := by
  simp only [cross2, extra2, Second.data_mul f.left, Second.data_mul f.right,
    Third.data_add, Third.data_scale]

theorem cross_three (f : DiagPole.Frame L R DiagPole.e) (A B A₂ B₂ T Q : JetFrame.M ℂ) :
    cross3 (data L L A) (data R R B) (data L L A₂) (data R R B₂)
      (data L R T) (data L R Q) = data L R (extra3 A B A₂ B₂ T Q) := by
  simp only [cross3, extra3, Second.data_mul f.left, Second.data_mul f.right,
    Third.data_add, Third.data_scale]

theorem cross_four (f : DiagPole.Frame L R DiagPole.e) (A B A₂ B₂ A₃ B₃ T Q E : JetFrame.M ℂ) :
    cross4 (data L L A) (data R R B) (data L L A₂) (data R R B₂)
      (data L L A₃) (data R R B₃) (data L R T) (data L R Q) (data L R E) =
      data L R (extra4 A B A₂ B₂ A₃ B₃ T Q E) := by
  simp only [cross4, extra4, Second.data_mul f.left, Second.data_mul f.right,
    Third.data_add, Third.data_scale]

theorem zero (L R : ComplexMat 4) : data L R (0 : JetFrame.M ℂ) = 0 := by
  rw [data,show join (0 : JetFrame.M ℂ) = 0 from rfl,Matrix.mul_zero,Matrix.zero_mul]

theorem action (f : DiagPole.Frame L R DiagPole.e) (e : D*R=L*join P)
    {U X : Mat 4 F} (k : critical U X)
    (x : low (-3) X) (p : part (-3) X = c⁻¹ • (L*DiagPole.lead ℂ*Rᵀ))
    (v : Jet.OverCoeff c r) (z : c ≠ 0)
    (w : ∀ i : B ℂ, datum (data L L (actC i)) *
      (X - (r*parameter^3)⁻¹ • datum (L*DiagPole.lead ℂ*Rᵀ)) = 0)
    (j : low 5 (U-(datum D + mono 1 (data L R T) + mono 2 (data L R Q) +
      mono 3 (data L R E) + mono 4 (data L R S))))
    (l : good L A) (m : good R B₁) (l₂ : good L A₂) (m₂ : good R B₂)
    (l₃ : good L A₃) (m₃ : good R B₃) (l₄ : good L A₄) (m₄ : good R B₄)
    (s₂ : v₂ᵀ=v₂) (s₃ : v₃ᵀ=v₃) (s₄ : v₄ᵀ=v₄)
    (t : T + A*P + P*B₁ = 0)
    (q : Q + actC v₂ * anchor + A₂*P + P*B₂ + extra2 A B₁ T = 0)
    (y : E + actC v₃ * anchor + A₃*P + P*B₃ +
      extra3 A B₁ A₂ B₂ T (Q + actC v₂ * anchor) = 0)
    (g : S + actC v₄ * anchor + A₄*P + P*B₄ +
      extra4 A B₁ A₂ B₂ A₃ B₃ T (Q + actC v₂ * anchor) (E + actC v₃ * anchor) = b • Y) :
    ∃ U' X' : Mat 4 F, critical U' X' ∧ low (-3) X' ∧
      part (-3) X' = c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ) ∧
      low 5 (U' - (datum D + mono 4 (b • data L R Y))) := by
  obtain ⟨a₂,a₂'⟩ := Second.stretch_plain f v₂ s₂
  obtain ⟨a₃,a₃'⟩ := Second.stretch_plain f v₃ s₃
  obtain ⟨a₄,a₄'⟩ := Second.stretch_plain f v₄ s₄
  obtain ⟨U₀,X₀,k₀,x₀,p₀,j₀⟩ := fourth_stretch (W:=L*DiagPole.lead ℂ*Rᵀ) k x j v z
    a₂ a₂' a₃ a₃' a₄ a₄' (w v₂) (w v₃) (w v₄)
  simp only [Second.anchor_mul f, Third.data_add] at j₀
  have a := quad_rotate (T:=b • data L R Y) k₀ x₀ j₀ l.1 l.2 m.1 m.2 l₂.1 l₂.2 m₂.1 m₂.2
    l₃.1 l₃.2 m₃.1 m₃.2 l₄.1 l₄.2 m₄.1 m₄.2
  have d := Second.data_eq f e
  rw [p₀,p] at a
  apply a
  all_goals simp only [d, cross_two f, cross_three f, cross_four f, Second.data_mul f.left,
      Second.data_mul f.right, Third.data_add, Third.data_scale, t,q,y,g,zero]

#print axioms action
end SP03.Series.JetFrame.Fourth
end
