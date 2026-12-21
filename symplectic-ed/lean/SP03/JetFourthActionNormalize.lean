module
public import SP03.JetFourthActionBefore
public import SP03.JetFourthActionFrame
public import SP03.JetTraceBlock

/-! The block diagonal transformation preserves the symplectic form
and the left bilinear metric, even for nonconstant coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.Normalize
open Matrix DiagPole
set_option maxHeartbeats 3400000
variable {L R : ComplexMat 4} {H : B F} {H₂ : B ℂ} {Y P : JetFrame.M F}

theorem sympl (i : H.det ≠ 0) : tr (diagLift H) * j * diagLift H = JetFrame.j := by
  have h := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr i)
  have t : (H⁻¹)ᵀ * Hᵀ = 1 := by rw [← transpose_mul,h,transpose_one]
  ext a b : 1
  simp only [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;> simp [diagLift,JetFrame.j,tr,Fin.sum_univ_succ,h,t]

theorem commute (H : B F) : h * diagLift H = diagLift H * JetFrame.h := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [diagLift,JetFrame.h,Matrix.mul_apply,Fin.sum_univ_succ]

theorem symplectic {L R : Mat 4 F} {e : F} (f : DiagPole.Frame L R e) (i : H.det ≠ 0) :
    Sp (data L L (diagLift H)) := by
  have z := congrArg join (sympl i)
  rw [join_mul,join_mul,join_tr,join_j] at z
  have w := congrArg (fun X : Mat 4 F => (back L)ᵀ * X * back L) f.left
  have p : (back L)ᵀ * Lᵀ = 1 := by rw [← transpose_mul,back_right f.left,transpose_one]
  simp only [Matrix.mul_assoc,back_right f.left,Matrix.mul_one] at w
  rw [← Matrix.mul_assoc,p,Matrix.one_mul] at w
  rw [Sp,data,transpose_mul,transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (std 4 F), ← Matrix.mul_assoc Lᵀ, ← Matrix.mul_assoc Lᵀ,
    f.left, ← Matrix.mul_assoc (J F), ← Matrix.mul_assoc (join (diagLift H))ᵀ,
    ← Matrix.mul_assoc (join (diagLift H))ᵀ, z,w]

theorem orthogonal {L R : Mat 4 F} {e : F} (f : DiagPole.Frame L R e) (i : H.det ≠ 0) :
    (data L L (diagLift H))ᵀ * data L L (diagLift H) = 1 := by
  let G := data L L (diagLift H)
  have u : G*L = L*join (diagLift H) := by
    unfold G data
    rw [Matrix.mul_assoc, back_left f.left,Matrix.mul_one]
  have m : std 4 F*G*L=G*std 4 F*L := by
    rw [Matrix.mul_assoc, u, ← Matrix.mul_assoc, f.eig, ← join_h, Matrix.mul_assoc G, f.eig,
      ← Matrix.mul_assoc G, u, ← join_h, Matrix.mul_assoc L, Matrix.mul_assoc L,
      ← DiagPhase.scalar_left, ← DiagPhase.scalar_right e (join (diagLift H)), ← join_mul, ← join_mul, commute]
  have t : std 4 F*G=G*std 4 F := by
    have a := congrArg (fun X : Mat 4 F => X*back L) m
    simpa only [Matrix.mul_assoc,back_right f.left,Matrix.mul_one] using a
  have a : Gᵀ * std 4 F * G = std 4 F := symplectic f i
  rw [Matrix.mul_assoc,t,← Matrix.mul_assoc] at a
  have b := congrArg (fun X : Mat 4 F => X*std 4 F) a
  simpa only [Matrix.mul_assoc,std_square, Matrix.mul_neg,Matrix.mul_one,neg_inj] using b

theorem act {L R : Mat 4 F} {e : F} (f : DiagPole.Frame L R e) (i : H.det ≠ 0)
    (k : critical (data L R P) (basis L R Y)) :
    critical (data L R (diagLift H * P)) (basis L R (diagLift H * Y)) := by
  have t := Jet.Action.critical_orthogonal k (symplectic f i) (orthogonal f i)
  have h (A : JetFrame.M F) (S : Mat 4 F) :
      data L L (diagLift H) * (L*join A*S) = L*join (diagLift H*A)*S := by
    rw [data,join_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (back L) L, back_left f.left, Matrix.one_mul]
  change critical (data L L (diagLift H) * (L*join P*back R))
    (data L L (diagLift H) * (L*join Y*Rᵀ)) at t
  rwa [h,h] at t

theorem tri (u : Diff 1 H 0) (p : readTwo H = H₂) : TriB H 1 0 H₂ :=
  fun i j => ⟨u.over i j,u.fixed_entry i j,u.coeff i j,congrArg (fun Z : B ℂ => Z i j) p⟩

theorem integral (u : Diff 1 H 0) : low 0 (join (diagLift H)) := by
  obtain ⟨U,V,v⟩ := (tri u rfl).inv (by simp)
  have w (i j : Fin 4) (a b : Fin 2) (t : ℚ) (lt : t < 0) :
      ((diagLift H i j) a b).coeff t = 0 := by
    have e := Jet.Over₂.one
    fin_cases i <;> fin_cases j <;> simp only [diagLift] <;> first
      | exact (u.over b a).1 t lt
      | exact (v.diff.over a b).1 t lt
      | exact (e a b).1 t lt
      | rfl
  exact fun i j t lt => w (place i) (place j) (lane i) (lane j) t lt

end SP03.Series.JetFrame.Normalize
end
