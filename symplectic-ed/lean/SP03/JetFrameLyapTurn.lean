module
public import SP03.JetFrameLyapSweep
public import SP03.Ramification

/-! Unramified coefficients via invariance under a full Hahn turn. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

open Jet

theorem low_one_of_turn {A : ComplexMat 4} {X : Mat 4 F} (a : over A X)
    (b : turn.mapMatrix X = X) : low 1 (X - datum A) := by
  intro i j r u
  rcases lt_trichotomy r 0 with l|l|l
  · exact (a.1.sub (datum_low A)) i j r l
  · subst r
    have t : part 0 (X - datum A) = 0 := by rw [part_sub,a.2,part_data,sub_self]
    exact congrArg (fun Z : ComplexMat 4 => Z i j) t
  have v : (X i j).coeff r = 0 := by
    by_contra ne
    have t : turn (X i j) = X i j := congrArg (fun Z : Mat 4 F => Z i j) b
    have w := turn_coeff (X i j) r
    rw [t] at w
    obtain ⟨k,rfl⟩ := (phase_one_iff r).mp (mul_right_cancel₀ ne (w.symm.trans (one_mul _).symm))
    norm_cast at u l
    omega
  change (X i j - HahnSeries.single 0 (A i j)).coeff r = 0
  simp [v,l.ne']

def FixedB (A : B F) := turn.mapMatrix A = A

namespace FixedB
variable {A C : B F}

theorem zero : FixedB 0 := map_zero _
theorem one : FixedB 1 := map_one _
theorem add (a : FixedB A) (b : FixedB C) : FixedB (A+C) := by
  unfold FixedB at *
  rw [map_add,a,b]

theorem mul (a : FixedB A) (b : FixedB C) : FixedB (A*C) := by
  unfold FixedB at *
  rw [map_mul,a,b]

theorem sub (a : FixedB A) (b : FixedB C) : FixedB (A-C) := by
  unfold FixedB at *
  rw [map_sub,a,b]

theorem neg (a : FixedB A) : FixedB (-A) := by
  unfold FixedB at *
  rw [map_neg,a]

theorem tr (a : FixedB A) : FixedB Aᵀ := congrArg Matrix.transpose (show turn.mapMatrix A=A from a)

theorem scale (a : FixedB A) {t : F} (u : turn t=t) : FixedB (t • A) := by
  ext i j : 1
  change turn (t * A i j) = t * A i j
  have w : turn (A i j) = A i j := congrArg (fun Z : B F => Z i j) a
  rw [map_mul,u,w]

theorem half (a : FixedB A) : FixedB (halfNeg A) := by
  exact a.neg.scale (by rw [map_inv₀,map_ofNat])

theorem put (A : B ℂ) : FixedB (putB A) := by
  unfold FixedB
  ext i j : 1
  change turn (DiagPole.cst (A i j)) = DiagPole.cst (A i j)
  ext r
  rw [turn_coeff]
  by_cases z : r=0
  · subst r; rw [(phase_one_iff 0).mpr ⟨0,by simp⟩,one_mul]
  simp [DiagPole.cst,HahnSeries.C,z]

theorem k : FixedB JetFrame.k := by rw [← put_k]; exact put _

theorem left (a : FixedB A) (b : FixedB C) (d : A.det ≠ 0) (t : A.trace ≠ 0) :
    FixedB (lyapLeft A C) := by
  apply lyapLeft_unique A C _ d t
  · exact congrArg turn.mapMatrix (lyapLeft_sym A C)
  have y := congrArg turn.mapMatrix (lyapLeft_skew A C d t)
  have tr (M : B F) : turn.mapMatrix Mᵀ = (turn.mapMatrix M)ᵀ := rfl
  unfold FixedB at a b
  rw [tr,map_add,map_mul,a,b,map_neg,map_add,map_mul,a,b] at y
  exact y

theorem right (a : FixedB A) (b : FixedB C) (d : A.det ≠ 0) (t : A.trace ≠ 0) :
    FixedB (lyapRight A C) := a.tr.left b.tr (by simpa using d) (by simpa using t)
end FixedB


def FixedM (D : M F) := ∀ i j, FixedB (D i j)

structure Plan.Fixed (w : Plan F) : Prop where
  U : FixedB w.U
  B₀ : FixedB w.B₀
  C : FixedB w.C
  A : FixedB w.A
  N : FixedB w.N
  P : FixedB w.P
  H : FixedB w.H
  Q : FixedB w.Q
  O : FixedB w.O
  S : FixedB w.S
  Z : FixedB w.Z


theorem fixed_solve {S Z : B F} {D : M F} (h : FixedM D) (s : FixedB S) (z : FixedB Z) :
    Plan.Fixed (solve D S Z) := by
  have a := (h 2 1).add (s.mul (h 1 1))
  have n := ((h 1 1).sub (z.mul a)).tr
  have v := (((h 2 3).add FixedB.one).sub (s.mul z)).add (s.mul ((h 1 3).sub z))
  exact ⟨(FixedB.k.mul (h 0 1)).neg,(FixedB.k.mul (h 0 2)).neg,(FixedB.k.mul (h 0 3)).neg,
    a,n,v,(h 1 2).add (z.mul n),((h 1 3).sub z).sub (z.mul v),
    (((h 2 2).add n).add (s.mul (h 1 2))).half,s,z⟩


namespace Plan.Fixed
variable {w : Plan F}
theorem linear (a : Plan.Fixed w) : FixedM w.linear := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact (a.Z.mul a.U.tr).neg.sub a.B₀.tr
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact (((a.S.mul a.Z).sub FixedB.one).mul a.U.tr).add (a.S.mul a.B₀.tr)
  · exact (a.O.mul a.U).neg
  · exact (a.O.mul a.B₀).neg
  · exact (a.O.mul a.C).neg
  · exact FixedB.zero
  · exact FixedB.k.mul ((FixedB.one.sub (a.O.tr.mul ((a.Z.mul a.A).add a.N.tr))).add a.P.tr)
  · exact FixedB.k.mul (a.Q.tr.sub (a.O.tr.mul (a.H.sub (a.Z.mul a.N))))
  · exact FixedB.k.mul (a.O.tr.mul ((a.Z.sub (a.Z.mul a.P)).sub a.Q))


end Plan.Fixed

theorem fixed_canonical {P : M ℂ} (T : M ℂ) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0) :
    Plan.Fixed (canonical (swept P T)) := by
  have h : FixedM (swept P T) := fun i j =>
    (FixedB.put (P i j)).add ((FixedB.put (T i j)).scale turn_s)
  have w := swept_over P T 1 1
  have d := w.det.ne hd
  have t := w.trace.ne ht
  exact fixed_solve h ((h 1 1).left (h 2 1) d t) ((h 1 1).right (h 1 2) d t)

theorem fixed_join {Y : M F} (h : FixedM Y) : turn.mapMatrix (join Y) = join Y :=
  Matrix.ext fun i j => congrArg (fun A : B F => A (lane i) (lane j)) (h (place i) (place j))

end SP03.Series.JetFrame
end
