module
public import SP03.JetAction
public import SP03.JetFrameSpan

/-! Transport of the infinitesimal frame motions into the original
symplectic and trace forms. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

variable {L R D : ComplexMat 4} {P A U : M ℂ} {e : ℂ}

theorem data_push (v : Lᵀ * std 4 ℂ * L = DiagPole.J ℂ) (A : M ℂ) :
    data L L A * L = L * join A := by
  rw [data, Matrix.mul_assoc, DiagPole.back_left v, Matrix.mul_one]

theorem data_pull (v : Lᵀ * std 4 ℂ * L = DiagPole.J ℂ)
    {S : ComplexMat 4} (s : Lᵀ * S * L = join U) (z : tr A * U + U * A = 0) :
    (data L L A)ᵀ * S + S * data L L A = 0 := by
  have y := congrArg join z
  rw [join_add, join_mul, join_mul, join_tr, ← s] at y
  have w : join (0 : M ℂ) = 0 := rfl
  rw [w] at y
  have p := congrArg (fun T : ComplexMat 4 => (DiagPole.back L)ᵀ * T * DiagPole.back L) y
  have t : (DiagPole.back L)ᵀ * Lᵀ = 1 := by
    rw [← transpose_mul, DiagPole.back_right v, transpose_one]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc] at p
  rw [DiagPole.back_right v, Matrix.mul_one, ← Matrix.mul_assoc (DiagPole.back L)ᵀ Lᵀ,
    t, Matrix.one_mul] at p
  simpa only [data, transpose_mul, Matrix.mul_assoc] using p

theorem data_lie (v : Lᵀ * std 4 ℂ * L = DiagPole.J ℂ) (z : tr A * j + j * A = 0) :
    lie (data L L A) := data_pull v (v.trans join_j.symm) z

theorem data_hop (v : DiagPole.Frame L R e) (A : M ℂ) :
    std 4 ℂ * data L L A * L = e • (L * join (h * A)) ∧
    data L L A * std 4 ℂ * L = e • (L * join (A * h)) := by
  constructor
  · rw [Matrix.mul_assoc, data_push v.left, ← Matrix.mul_assoc, v.eig, ← join_h,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← join_mul]
  · rw [Matrix.mul_assoc, v.eig, ← Matrix.mul_assoc, data_push v.left, ← join_h,
      Matrix.mul_smul, Matrix.mul_assoc, ← join_mul]

theorem data_cancel (v : Lᵀ * std 4 ℂ * L = DiagPole.J ℂ)
    {S T : ComplexMat 4} (a : S * std 4 ℂ * L = T * std 4 ℂ * L) : S = T := by
  have p := congrArg (fun X : ComplexMat 4 => X * DiagPole.back L * std 4 ℂ) a
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc L, DiagPole.back_right v,
    Matrix.one_mul, std_square, Matrix.mul_neg, Matrix.mul_one, neg_inj] using p

theorem left_act (v : DiagPole.Frame L R e) (a b c d : B ℂ) :
    lie (data L L (actA a b c d)) ∧ skew (data L L (actA a b c d)) := by
  let A := actA a b c d
  have l : lie (data L L A) := by
    apply data_lie v.left
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, actA, j, tr, A, Fin.sum_univ_succ]
  have t : h * A = A * h := by
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, actA, h, A, Fin.sum_univ_succ]
  refine ⟨l, data_cancel v.left ?_⟩
  change (data L L A)ᵀ * std 4 ℂ * L = -data L L A * std 4 ℂ * L
  have l' := eq_neg_of_add_eq_zero_left l
  rw [l', Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    (data_hop v A).1, (data_hop v A).2, t]

theorem right_act (v : DiagPole.Frame L R e) (f jj : B ℂ) (hj : jjᵀ = jj) :
    lie (data R R (actB f jj)) ∧ skew (data R R (actB f jj)) := by
  constructor
  · apply data_lie v.right
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, actB, j, tr, hj, Fin.sum_univ_succ]
  have t : tr (actB f jj) * g + g * actB f jj = 0 := by
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, actB, g, tr, hj, Fin.sum_univ_succ]
  have s : Rᵀ * (1 : ComplexMat 4) * R = join g := by
    rw [Matrix.mul_one, v.metric, join_g]
  have w := data_pull v.right s t
  rw [Matrix.mul_one, Matrix.one_mul] at w
  exact eq_neg_of_add_eq_zero_left w

theorem stretch_act (v : DiagPole.Frame L R e) (ss : B ℂ) (hs : ssᵀ = ss) (r : ℂ) :
    lie (r • data L L (actC ss)) ∧ (r • data L L (actC ss))ᵀ = r • data L L (actC ss) := by
  let A := actC ss
  have l : lie (data L L A) := by
    apply data_lie v.left
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, actC, j, tr, hs, A, Fin.sum_univ_succ]
  have t : h * A = -(A * h) := by
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, actC, h, A, Fin.sum_univ_succ]
  have q : (data L L A)ᵀ = data L L A := by
    apply data_cancel v.left
    have l' := eq_neg_of_add_eq_zero_left l
    rw [l', Matrix.neg_mul, (data_hop v A).1, (data_hop v A).2, t, join_neg,
      Matrix.mul_neg, smul_neg, neg_neg]
  constructor
  · change lie (r • data L L A)
    rw [lie] at l ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, l, smul_zero]
  · rw [transpose_smul, q]

theorem scale_push (v : DiagPole.Frame L R e) (C : M ℂ) {c : ℂ} (z : c ≠ 0) :
    (2 : ℂ) • (((c/2) • data L L C) * (c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ))) =
      data L R (C * anchor) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    show (2:ℂ) * (c / 2) * c⁻¹ = 1 by field_simp, one_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, data_push v.left, anchor_eq, data,
    join_mul, join_mul, join_g, join_lead, ← v.metric]
  simp only [Matrix.mul_assoc, DiagPole.back_right v.right, Matrix.mul_one]

theorem frame_action (v : DiagPole.Frame L R e) (d : D * R = L * join P)
    {U X : Mat 4 F} {T : M ℂ} {c : ℂ} (z : c ≠ 0)
    (r : critical U X)
    (p : low 0 (X - mono (-1) (c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ))))
    (w : DiagPhase.Jet U D (data L R (T + c • (canonical P).linear)))
    (a₁ b₁ c₁ d₁ f₁ jj ss : B ℂ) (hj : jjᵀ = jj) (hs : ssᵀ = ss) :
    ∃ U' X' : Mat 4 F, critical U' X' ∧ low (-1) X' ∧
      part (-1) X' = c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ) ∧
      DiagPhase.Jet U' D (data L R
        (T + actA a₁ b₁ c₁ d₁ * P + P * actB f₁ jj + actC ss * anchor + c • (canonical P).linear)) := by
  obtain ⟨a, a'⟩ := left_act v a₁ b₁ c₁ d₁
  obtain ⟨b, b'⟩ := right_act v f₁ jj hj
  obtain ⟨s, s'⟩ := stretch_act v ss hs (c/2)
  obtain ⟨U', X', k', x', y', w'⟩ := Jet.action r p w a a' b b' s s'
  refine ⟨U', X', k', x', y', ?_⟩
  have l (A : M ℂ) : data L L A * D = data L R (A * P) := by
    have e₁ : D = L * join P * DiagPole.back R := by
      rw [← d, Matrix.mul_assoc, DiagPole.back_right v.right, Matrix.mul_one]
    rw [e₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, data_push v.left, Matrix.mul_assoc L,
      ← join_mul]
    rfl
  have b₀ (B : M ℂ) : D * data R R B = data L R (P * B) := by
    rw [data, data, join_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, d, Matrix.mul_assoc L]
  rw [l, b₀, scale_push v _ z] at w'
  convert w' using 1
  simp only [data, join_add, Matrix.mul_add, Matrix.add_mul]
  abel

#print axioms frame_action

end SP03.Series.JetFrame
end
