module
public import SP03.JetFrameCubeSweep

/-! Transfer of cubic coefficients through the frame, with explicit Hahn error bounds. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open DiagPole

theorem data_sub {K : Type} [Field K] (L R : Mat 4 K) (A B : JetFrame.M K) :
    data L R (A-B) = data L R A - data L R B := by
  unfold data
  rw [show join (A-B) = join A - join B from rfl,Matrix.mul_sub,Matrix.sub_mul]

theorem third_shift (A : ComplexMat 4) : parameter^3 • put A = mono 3 A :=
  Matrix.ext fun i j => third_const (A i j)

theorem third_step (A : ComplexMat 4) : parameter • mono 2 A = mono 3 A := by
  rw [← shrink2,smul_smul,← pow_succ',third_shift]

theorem two_step (A : ComplexMat 4) : parameter^2 • mono 1 A = mono 3 A := by
  rw [← shrinking,smul_smul,← pow_succ,third_shift]

theorem parameter_add_three (A B : ComplexMat 4) : mono 3 (A+B) = mono 3 A + mono 3 B := by
  rw [← third_step,parameter_add_two,DiagPhase.scalar_plus,third_step,third_step]

theorem diff_basis {D T : JetFrame.M ℂ} {Y : JetFrame.M F} (L R : ComplexMat 4)
    (h : DiffM D Y T) : DiagPhase.Jet (basis (put L) (put R) Y)
      (basis L R D) (basis L R T) := by
  have a := ((DiagPhase.Jet.const L).mul h.jet).mul (DiagPhase.Jet.const Rᵀ)
  simp only [Matrix.zero_mul,zero_add,Matrix.mul_zero,add_zero] at a
  rw [basis,← DiagPole.put_tr]
  exact a

theorem cubic_data (L R : ComplexMat 4) (P T T₂ T₃ : JetFrame.M ℂ) :
    data (put L) (put R) (cubic P T T₂ T₃) =
      datum (data L R P) + mono 1 (data L R T) + mono 2 (data L R T₂) + mono 3 (data L R T₃) := by
  rw [cubic,data_add,arc_data,data_smul,← put_data,third_shift]

theorem cubic_linear (L R : ComplexMat 4) {P T T₂ T₃ : JetFrame.M ℂ}
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0) :
    low 3 (data (put L) (put R) (canonical (cubic P T T₂ T₃)).linear -
      (datum (data L R (canonical P).linear) + mono 1 (data L R (linearDeriv P T)) +
        mono 2 (data L R (linearDeriv P T₂ + linThird P T)))) := by
  have a := (diff_solve (cubic_diff P T T₂ T₃) hd ht).linear
  have b := (twin_solve (cubic_twin P T T₂ T₃) hd ht).linear
  have r : low 3 (join ((canonical (cubic P T T₂ T₃)).linear -
      arc (canonical P).linear (linearDeriv P T) (linearDeriv P T₂ + linThird P T))) := by
    rw [show join ((canonical (cubic P T T₂ T₃)).linear -
        arc (canonical P).linear (linearDeriv P T) (linearDeriv P T₂ + linThird P T)) =
        join (canonical (cubic P T T₂ T₃)).linear -
        join (arc (canonical P).linear (linearDeriv P T) (linearDeriv P T₂ + linThird P T)) from rfl,
      arc,swept,join_add,join_add,join_smul,join_smul,← put_join,← put_join,
      ← put_join,shrinking,shrink2]
    exact fun i j => read_three (a (place i) (place j)) (b (place i) (place j)) (lane i) (lane j)
  have m := low_data L R r
  rwa [data_sub,arc_data] at m

theorem cubic_step₁ {X : Mat 4 F} {A V Q : ComplexMat 4}
    (k : low 3 (X-(datum A + mono 1 V + mono 2 Q))) :
    low 4 (parameter • X - (mono 1 A + mono 2 V + mono 3 Q)) := by
  have q := rate_low 1 k
  change low (3+1) (parameter • (X - (put A + mono 1 V + mono 2 Q))) at q
  rwa [show (3:ℚ)+1=4 by norm_num,DiagPhase.scalar_minus,DiagPhase.scalar_plus,
    DiagPhase.scalar_plus,shrinking,parameter_step,third_step] at q

theorem cubic_step₂ {X : Mat 4 F} {A V : ComplexMat 4} (k : DiagPhase.Jet X A V) :
    low 4 (parameter^2 • X - (mono 2 A + mono 3 V)) := by
  have q := rate_low 1 (rate_low 1 (show low 2 _ from k))
  change low (2+1+1) (parameter • parameter • (X - (put A + mono 1 V))) at q
  rwa [show (2:ℚ)+1+1=4 by norm_num,smul_smul,← sq,DiagPhase.scalar_minus,
    DiagPhase.scalar_plus,shrink2,two_step] at q

theorem regular_step {X : Mat 4 F} {A : ComplexMat 4} (k : low 1 (X - datum A)) :
    low 2 (parameter • X - mono 1 A) := by
  have q := rate_low 1 k
  change low (1+1) (parameter • (X - put A)) at q
  rwa [one_add_one_eq_two,DiagPhase.scalar_minus,shrinking] at q

theorem basis_add {K : Type} [Field K] (L R : Mat 4 K) (A B : JetFrame.M K) :
    basis L R (A+B) = basis L R A + basis L R B := by
  rw [basis,join_add,Matrix.mul_add,Matrix.add_mul]
  rfl

end SP03.Series.JetFrame
end
