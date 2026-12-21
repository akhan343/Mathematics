module
public import SP03.JetFrameLyapScale

/-! The exact Laurent solution and the data jet with a variable nonzero rate coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

theorem data_add {K : Type} [Field K] (L R : Mat 4 K) (A B : M K) :
    data L R (A+B) = data L R A + data L R B := by
  rw [data,join_add,Matrix.mul_add,Matrix.add_mul]
  rfl

theorem data_smul {K : Type} [Field K] (L R : Mat 4 K) (c : K) (A : M K) :
    data L R (c • A) = c • data L R A := by
  rw [data,join_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem data_swept (L R : ComplexMat 4) (P T : M ℂ) :
    data (DiagPole.put L) (DiagPole.put R) (swept P T) =
      datum (data L R P) + mono 1 (data L R T) := by
  rw [swept,data_add,data_smul,← put_data,← put_data,DiagPole.shrinking]
  rfl

theorem mono_add (A B : ComplexMat 4) : mono 1 (A+B) = mono 1 A + mono 1 B := by
  rw [DiagPhase.step_eq,DiagPhase.put_plus,DiagPhase.scalar_plus,← DiagPhase.step_eq,
    ← DiagPhase.step_eq]

theorem input_slope (L R : ComplexMat 4) {P T : M ℂ} {p : Plan ℂ} {w : Plan F}
    (c : ℂ) (a : Plan.Over p w) (b : Plan.Fixed w) (v : w.finite = swept P T) :
    DiagPhase.Jet (input (DiagPole.put L) (DiagPole.put R) w (rate c))
      (data L R P) (data L R (T+c • p.linear)) := by
  have t := low_one_of_turn (over_join.mp a.linear) (fixed_join b.linear)
  have u := low_data L R (Y := w.linear - putM p.linear) t
  have w1 : data (DiagPole.put L) (DiagPole.put R) (w.linear - putM p.linear) =
      data (DiagPole.put L) (DiagPole.put R) w.linear - DiagPole.put (data L R p.linear) := by
    rw [put_data]
    unfold data
    rw [show join (w.linear - putM p.linear) = join w.linear - join (putM p.linear) from rfl,
      Matrix.mul_sub,Matrix.sub_mul]
  rw [w1] at u
  have k := rate_low c u
  rw [one_add_one_eq_two,DiagPhase.scalar_minus,rate_one] at k
  have m := k.add (rate_sq c (low_data L R (over_join.mp a.quadratic).1))
  rw [DiagPhase.Jet,input,v,data_swept,data_add,data_smul,mono_add]
  convert m using 1
  abel

theorem velocity {D L R : ComplexMat 4} {P T : M ℂ} {c : ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0)
    (d : D*R=L*join P) (h : FreeBlocks T) (z : c ≠ 0) :
    ∃ U X : Mat 4 F, critical U X ∧
       low 0 (X - mono (-1) (c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ))) ∧
       DiagPhase.Jet U D (data L R (T+c • (canonical P).linear)) := by
  obtain ⟨v,w,a⟩ := canonical_lift (swept_over P T) (swept_shape s h) hd ht
  have i : DiagPole.ei ≠ 0 := by
    intro u
    have b := DiagPole.ei_sq
    simp [u] at b
  have b := input_slope L R c a (fixed_canonical T hd ht) w
  have e : data L R P = D := by
    rw [data,← d,Matrix.mul_assoc,DiagPole.back_right f.right,Matrix.mul_one]
  rw [e] at b
  exact ⟨_,_,critical_pair f.put_frame v (rate_ne z) i, polar L R z a, b⟩

#print axioms velocity

end SP03.Series.JetFrame
end
