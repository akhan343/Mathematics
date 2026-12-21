module
public import SP03.JetThirdAction
public import SP03.JetSecondActionFrame
public import SP03.JetFrameMarkExtra

/-! Transport the cubic action and its two cancellation conditions
through the symplectic frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.Third
open Matrix Second
set_option maxHeartbeats 3000000
variable {L R D : ComplexMat 4} {P T T' T'' Y A B₀ C A' B' C' A'' B'' C'' N : M ℂ} {r : ℂ}

theorem data_add (X Y : M ℂ) : data L R X + data L R Y = data L R (X+Y) := by
  rw [data,data,data,join_add,Matrix.mul_add,Matrix.add_mul]

theorem data_sub (X Y : M ℂ) : data L R X - data L R Y = data L R (X-Y) := by
  rw [data,data,data,show join (X-Y) = join X - join Y from rfl,Matrix.mul_sub,Matrix.sub_mul]

theorem data_scale (c : ℂ) (X : M ℂ) : c • data L R X = data L R (c • X) := by
  rw [data,data,join_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem data_basis (f : DiagPole.Frame L R DiagPole.e) (X : M ℂ) :
    basis L R X = data L R (X*g) := by
  rw [basis,data,join_mul,join_g,← f.metric]
  simp only [Matrix.mul_assoc,DiagPole.back_right f.right,Matrix.mul_one]

theorem data_lead (f : DiagPole.Frame L R DiagPole.e) :
    L * DiagPole.lead ℂ * Rᵀ = data L R anchor := by
  rw [anchor_eq,← data_basis f,basis,join_lead]

theorem right_sum (f : DiagPole.Frame L R DiagPole.e) (a b c : B ℂ)
    (hb : bᵀ=b) (hc : cᵀ= -c) :
    lie (data R R (actB a b + spinB 0 c)) ∧ skew (data R R (actB a b + spinB 0 c)) := by
  obtain ⟨l,x⟩ := right_act f a b hb
  obtain ⟨m,y⟩ := spinB_act f 0 c hc
  rw [← data_add]
  unfold lie at l m
  unfold skew at x y
  constructor
  · rw [lie,transpose_add,Matrix.add_mul,Matrix.mul_add,add_add_add_comm,
      l,m,add_zero]
  · rw [skew,transpose_add,x,y,neg_add]

theorem secondTerm_data (f : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P)
    (A B₀ C T T' : M ℂ) :
    Jet.secondTerm D (data L R (T' + linearDeriv P T + (canonical P).quadratic))
        (data L L A) (data R R B₀) (data L L C) =
      data L R (T' + spinAccel P T A B₀ C) := by
  rw [data_eq f d]
  simp only [Jet.secondTerm, Jet.Action.radial, Second.data_mul f.left, Second.data_mul f.right, data_scale, data_sub]
  congr 1
  unfold spinAccel
  abel

theorem second_cancel (f : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P)
    (z : T' + spinAccel P T A B₀ C + C' * anchor + A' * P + P * B' = 0) :
    Jet.secondTerm D (data L R (T' + linearDeriv P T + (canonical P).quadratic))
      (data L L A) (data R R B₀) (data L L C) +
      data L L C' * (L * DiagPole.lead ℂ * Rᵀ) + data L L A' * D + D * data R R B' = 0 := by
  rw [secondTerm_data f d,data_eq f d,data_lead f]
  simp only [Second.data_mul f.left, Second.data_mul f.right, data_add, z]
  rw [data,show join (0 : M ℂ) = 0 from rfl,Matrix.mul_zero,Matrix.zero_mul]

theorem third_ident (f : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P)
    (z : T'' + markAccel P T T' A B₀ C (markExtra P T A B₀ C C' N) +
      C'' * anchor + A'' * P + P * B'' = r • Y) :
    Jet.thirdTerm D (L * DiagPole.lead ℂ * Rᵀ) (basis L R (canonical P).middle)
      (basis L R (middleDeriv P T + (canonical P).last))
      (data L R (T + (canonical P).linear))
      (data L R (T' + linearDeriv P T + (canonical P).quadratic))
      (data L R (T'' + linearDeriv P T' + N + quadDeriv P T))
      (data L L A) (data R R B₀) (data L L C) (data L L C') +
      data L L C'' * (L * DiagPole.lead ℂ * Rᵀ) + data L L A'' * D + D * data R R B'' =
        r • data L R Y := by
  rw [Jet.thirdTerm, secondTerm_data f d, data_eq f d, data_lead f, data_basis f, data_basis f]
  simp only [Jet.Action.cubic, Second.data_mul f.left, Second.data_mul f.right, data_scale, data_sub, data_add]
  rw [← z]
  congr 1
  unfold markAccel markExtra
  dsimp only
  abel

theorem mark_action (g : DiagPole.Frame L R DiagPole.e) (e : D*R=L*join P)
    {U X : Mat 4 F} {a b c d f u v v' a' b' c' d' f' j' u' a'' b'' c'' d'' f'' j'' v'' : B ℂ}
    (k : critical U X)
    (x : low 2 (X - (mono (-1) (L * DiagPole.lead ℂ * Rᵀ) + datum (basis L R (canonical P).middle)
      + mono 1 (basis L R (middleDeriv P T + (canonical P).last)))))
    (j : low 4 (U - (datum D + mono 1 (data L R (T + (canonical P).linear)) +
      mono 2 (data L R (T' + linearDeriv P T + (canonical P).quadratic)) +
      mono 3 (data L R (T'' + linearDeriv P T' + N + quadDeriv P T)))))
    (hu : uᵀ = -u) (hv : vᵀ = v) (hv' : v'ᵀ = v') (hj : j'ᵀ = j') (hu' : u'ᵀ = -u')
    (hj' : j''ᵀ = j'') (hv'' : v''ᵀ = v'')
    (z : T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0)
    (z' : T' + spinAccel P T (actA a b c d) (spinB f u) (actC v) +
      actC v' * anchor + actA a' b' c' d' * P + P * (actB f' j' + spinB 0 u') = 0)
    (z'' : T'' + markAccel P T T' (actA a b c d) (spinB f u) (actC v)
        (markExtra P T (actA a b c d) (spinB f u) (actC v) (actC v') N) +
      actC v'' * anchor + actA a'' b'' c'' d'' * P + P * actB f'' j'' = r • Y) :
    ∃ U' X' : Mat 4 F, critical U' X' ∧ low (-1) X' ∧
      part (-1) X' = L * DiagPole.lead ℂ * Rᵀ ∧
      low 4 (U' - (datum D + mono 3 (r • data L R Y))) := by
  obtain ⟨m,m₁⟩ := left_act g a b c d
  obtain ⟨n,n₁⟩ := spinB_act g f u hu
  obtain ⟨p,p₁⟩ := stretch_plain g v hv
  obtain ⟨m',m₂⟩ := left_act g a' b' c' d'
  obtain ⟨n',n₂⟩ := right_sum g f' j' u' hj hu'
  obtain ⟨p',p₂⟩ := stretch_plain g v' hv'
  obtain ⟨m'',m₃⟩ := left_act g a'' b'' c'' d''
  obtain ⟨n'',n₃⟩ := right_act g f'' j'' hj'
  obtain ⟨p'',p₃⟩ := stretch_plain g v'' hv''
  have w := Jet.third_zero k x j m m₁ n n₁ p p₁ m' m₂ n' n₂ p' p₂ m'' m₃ n'' n₃ p'' p₃
    (middle_mul g v _) (first g e z) (second_cancel g e z')
  rwa [third_ident g e z''] at w

#print axioms mark_action

end SP03.Series.JetFrame.Third
end
