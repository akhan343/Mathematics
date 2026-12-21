module
public import SP03.JetFourthActionScale
public import SP03.JetFourthActionPole

/-! The order-two change of the leading row contributes one explicit
quartic term. Its block (3,0) vanishes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.Fourth
open Matrix Jet.Action
set_option maxHeartbeats 3500000
variable {L R D : ComplexMat 4} {P T Q E S Y A B₁ A₂ B₂ A₃ B₃ A₄ B₄ : JetFrame.M ℂ}
    {v₂ v₃ v₄ H₂ : B ℂ} {c b : ℂ}

theorem action_before (f : DiagPole.Frame L R DiagPole.e) (e : D*R=L*join P)
    {U : Mat 4 F} (k : Before L R U c H₂)
    (j : low 5 (U-(datum D + mono 1 (data L R T) + mono 2 (data L R Q) +
      mono 3 (data L R E) + mono 4 (data L R S))))
    (l : good L A) (m : good R B₁) (l₂ : good L A₂) (m₂ : good R B₂)
    (l₃ : good L A₃) (m₃ : good R B₃) (l₄ : good L A₄) (m₄ : good R B₄)
    (s₂ : v₂ᵀ=v₂) (s₃ : v₃ᵀ=v₃) (s₄ : v₄ᵀ=v₄)
    (t : T + A*P + P*B₁ = 0)
    (q : Q + actC v₂ * anchor + A₂*P + P*B₂ + extra2 A B₁ T = 0)
    (y : E + actC v₃ * anchor + A₃*P + P*B₃ +
      extra3 A B₁ A₂ B₂ T (Q + actC v₂ * anchor) = 0)
    (g : S + Normalize.error H₂ v₂ + actC v₄ * anchor + A₄*P + P*B₄ +
      extra4 A B₁ A₂ B₂ A₃ B₃ T (Q + actC v₂ * anchor) (E + actC v₃ * anchor) = b • Y) :
    ∃ U' X' : Mat 4 F, critical U' X' ∧ low (-3) X' ∧
      part (-3) X' = c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ) ∧
      low 5 (U' - (datum D + mono 4 (b • data L R Y))) := by
  obtain ⟨a₂,a₂'⟩ := Second.stretch_plain f v₂ s₂
  obtain ⟨a₃,a₃'⟩ := Second.stretch_plain f v₃ s₃
  obtain ⟨a₄,a₄'⟩ := Second.stretch_plain f v₄ s₄
  obtain ⟨Z,G,r,v,z,g₀,j',w,t₀⟩ := Normalize.before_pair f k
  obtain ⟨U₀,X₀,k₀,x₀,p₀,j₀⟩ := adjusted_stretch v z j' g₀ t₀ j
    a₂ a₂' a₃ a₃' a₄ a₄' (w v₂) (w v₃) (w v₄)
  simp only [Second.anchor_mul f, Normalize.error_map f, Third.data_add,
    ← add_assoc S (Normalize.error H₂ v₂)] at j₀
  have a := quad_rotate (T:=b • data L R Y) k₀ x₀ j₀ l.1 l.2 m.1 m.2 l₂.1 l₂.2 m₂.1 m₂.2
    l₃.1 l₃.2 m₃.1 m₃.2 l₄.1 l₄.2 m₄.1 m₄.2
  have d := Second.data_eq f e
  rw [p₀] at a
  apply a
  all_goals simp only [d, cross_two f, cross_three f, cross_four f, Second.data_mul f.left,
      Second.data_mul f.right, Third.data_add, Third.data_scale, t,q,y,g,zero]

#print axioms action_before
end SP03.Series.JetFrame.Fourth
end
