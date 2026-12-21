module
public import SP03.JetSecondAction
public import SP03.JetFrameSpinTest

/-! Transport of the first and second velocity conditions from two-by-two
block frames to the original trace pairing. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3000000

namespace Second

variable {L R D : ComplexMat 4} {P T T' Y A B₁ C A' B' C' : M ℂ} {r : ℂ}

theorem data_mul {K : ComplexMat 4} (v : Rᵀ * std 4 ℂ * R = DiagPole.J ℂ) (A B : M ℂ) :
    data L R A * data R K B = data L K (A*B) := by
  rw [data, data, data, join_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (DiagPole.back R) R, DiagPole.back_left v, Matrix.one_mul]

theorem data_eq (v : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P) :
    D = data L R P := by
  rw [data, ← d, Matrix.mul_assoc, DiagPole.back_right v.right, Matrix.mul_one]

theorem anchor_mul (v : DiagPole.Frame L R DiagPole.e) (C : M ℂ) :
    data L L C * (L * DiagPole.lead ℂ * Rᵀ) = data L R (C * anchor) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, data_push v.left, anchor_eq, data,
    join_mul, join_mul, join_g, join_lead, ← v.metric]
  simp only [Matrix.mul_assoc, DiagPole.back_right v.right, Matrix.mul_one]

theorem middle_mul (v : DiagPole.Frame L R DiagPole.e) (c : B ℂ) (p : Plan ℂ) :
    data L L (actC c) * basis L R p.middle = 0 := by
  have z : actC c * p.middle = 0 := by
    ext i l : 1
    fin_cases i <;> fin_cases l <;> simp [actC,Plan.middle,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [basis, ← Matrix.mul_assoc, ← Matrix.mul_assoc, data_push v.left, Matrix.mul_assoc L,
    ← join_mul, z, show join (0 : M ℂ) = 0 from rfl, Matrix.mul_zero, Matrix.zero_mul]

theorem first (v : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P)
    (t : T + (canonical P).linear + C * anchor + A * P + P * B₁ = 0) :
    data L R (T + (canonical P).linear) + data L L C * (L * DiagPole.lead ℂ * Rᵀ) +
    data L L A * D + D * data R R B₁ = 0 := by
  rw [anchor_mul v, data_eq v d, data_mul v.left, data_mul v.right]
  have w := congrArg (data L R) t
  simpa only [data, join_add, Matrix.mul_add, Matrix.add_mul, show join (0 : M ℂ) = 0 from rfl,
    Matrix.mul_zero, Matrix.zero_mul] using w

theorem second (v : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P) {c : B ℂ}
    (t : T' + spinAccel P T A B₁ (actC c) + C' * anchor + A' * P + P * B' = r • Y) :
    data L R (T' + linearDeriv P T + (canonical P).quadratic) +
      data L L (actC c) * basis L R (canonical P).middle -
      (1/2:ℂ) • (data L L (actC c) * D) -
      (1/2:ℂ) • (data L L A * data L L A * D) - data L L A * D * data R R B₁ -
      (1/2:ℂ) • (D * data R R B₁ * data R R B₁) +
      data L L C' * (L * DiagPole.lead ℂ * Rᵀ) + data L L A' * D + D * data R R B' =
        r • data L R Y := by
  rw [middle_mul v, add_zero, anchor_mul v, data_eq v d]
  simp only [data_mul v.left, data_mul v.right]
  have w := congrArg (data L R) t
  have z (A B : M ℂ) : join (A - B) = join A - join B := rfl
  simp only [spinAccel, data, join_add, z, join_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul] at w ⊢
  rw [← w]
  abel

theorem stretch_plain (f : DiagPole.Frame L R DiagPole.e) (v : B ℂ) (hv : vᵀ = v) :
    lie (data L L (actC v)) ∧ (data L L (actC v))ᵀ = data L L (actC v) := by
  simpa only [one_smul] using stretch_act f v hv 1

theorem spin_action (g : DiagPole.Frame L R DiagPole.e) (e : D*R=L*join P)
    {U X : Mat 4 F} {a b c d f u v a' b' c' d' f' j' v' : B ℂ}
    (k : critical U X)
    (x : low 1 (X - (mono (-1) (L * DiagPole.lead ℂ * Rᵀ) + datum (basis L R (canonical P).middle))))
    (j : low 3 (U - (datum D + mono 1 (data L R (T + (canonical P).linear)) +
      mono 2 (data L R (T' + linearDeriv P T + (canonical P).quadratic)))))
    (hu : uᵀ = -u) (hv : vᵀ = v) (hj : j'ᵀ = j') (hv' : v'ᵀ = v')
    (z : T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0)
    (z' : T' + spinAccel P T (actA a b c d) (spinB f u) (actC v) +
      actC v' * anchor + actA a' b' c' d' * P + P * actB f' j' = r • Y) :
    ∃ U' X' : Mat 4 F, critical U' X' ∧ low (-1) X' ∧
      part (-1) X' = L * DiagPole.lead ℂ * Rᵀ ∧
      low 3 (U' - (datum D + mono 2 (r • data L R Y))) := by
  obtain ⟨m,m₁⟩ := left_act g a b c d
  obtain ⟨n,n₁⟩ := spinB_act g f u hu
  obtain ⟨p,p₁⟩ := stretch_plain g v hv
  obtain ⟨m',m₂⟩ := left_act g a' b' c' d'
  obtain ⟨n',n₂⟩ := right_act g f' j' hj
  obtain ⟨p',p₂⟩ := stretch_plain g v' hv'
  have w := Jet.second_zero k x j m m₁ n n₁ p p₁ m' m₂ n' n₂ p' p₂ (first g e z)
  rwa [second g e z'] at w

#print axioms spin_action

end Second
end SP03.Series.JetFrame
end
