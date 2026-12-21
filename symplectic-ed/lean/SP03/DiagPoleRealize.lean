module
public import SP03.DiagPoleEscape
public import SP03.AlgBridgeLines
public import SP03.TripleMirror

/-! Symmetries of quadratic deformations with prescribed leading matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

open Triple PrimeLift
variable {d : I → ℂ} {W : M ℂ}

def Realizes (d : I → ℂ) (W : M ℂ) : Prop :=
  ∃ (E N : M ℂ) (X : M F),
    critical (datum (diagonal d) + mono 1 E + mono 2 N) X ∧ low (-1) X ∧ part (-1) X=W

theorem from_frame {L R : M ℂ} {x y : Plan ℂ} (f : Frame L R e)
    (a : diagonal d * R = L * double (x.finitePart e) (y.finitePart e)) :
    Realizes d (L * lead ℂ * Rᵀ) := by
  obtain ⟨E,N,c,_⟩ := quadratic_frame f a
  rw [shrinking,shrink2] at c
  exact ⟨E,N,_,c,exact_lead L R x y⟩

theorem Realizes.tr (r : Realizes d W) : Realizes d Wᵀ := by
  obtain ⟨E,N,X,c,l,a⟩ := r
  obtain ⟨g⟩ := complex_model
  have b {U : M F} (k : critical U X) : critical Uᵀ Xᵀ :=
    (Series.transport g _ _).mpr (Projective.transpose_critical ((Series.transport g _ _).mp k))
  have z := b c
  rw [transpose_add,transpose_add,show (datum (diagonal d))ᵀ = datum (diagonal d) from
    congrArg datum (diagonal_transpose d)] at z
  exact ⟨Eᵀ,Nᵀ,Xᵀ,z,l.tr,by rw [part_transpose,a]⟩

theorem mirror_critical {U X : M F} (k : critical U X) : critical (mirror U) (mirror X) := by
  obtain ⟨g⟩ := complex_model
  have b {B Z : M ℂ} (p : critical B Z) : critical (mirror B) (mirror Z) := by
    have plus (A B : M ℂ) : mirror (A+B)=mirror A+mirror B := by
      simp [mirror,Matrix.mul_add,Matrix.add_mul]
    have sub (A B : M ℂ) : mirror (A-B)=mirror A-mirror B := by
      simp [mirror,Matrix.mul_sub,Matrix.sub_mul]
    have z : mirror (0 : M ℂ)=0 := by simp [mirror]
    rw [complex_equations] at p ⊢
    have s := congrArg mirror p
    simp only [eqs,plus,sub,mirror_tr,mirror_mul,mirror_j,z] at s
    simp only [eqs,Matrix.neg_mul,Matrix.mul_neg,transpose_neg,neg_neg] at s ⊢
    exact neg_eq_zero.mp (by convert s using 1; abel)
  apply (Series.transport g _ _).mpr
  change critical (g.toRingHom.mapMatrix (mirror U)) (g.toRingHom.mapMatrix (mirror X))
  rw [mirror_map,mirror_map]
  exact b ((Series.transport g _ _).mp k)

theorem Realizes.reflect (r : Realizes d W) : Realizes d (mirror W) := by
  obtain ⟨E,N,X,c,l,a⟩ := r
  have z := mirror_critical c
  have plus (A B : M F) : mirror (A+B)=mirror A+mirror B := by
    simp [mirror,Matrix.mul_add,Matrix.add_mul]
  have lm {K : Type} [Field K] (x : K) : -1*x = -x := neg_one_mul x
  have rm {K : Type} [Field K] (x : K) : x* -1 = -x := mul_neg_one x
  have b (q : ℚ) (Z : M ℂ) : mirror (mono q Z)=mono q (mirror Z) := by
    ext i j : 1
    cases i <;> cases j <;> simp [mirror,parity,mono,lm,rm]
  have k : mirror (datum (diagonal d))=datum (diagonal d) := by
    change mirror (mono 0 (diagonal d))=_
    rw [b,mirror_diag]; rfl
  rw [plus,plus,k,b,b] at z
  have g (q : ℚ) : part q (mirror X)=mirror (part q X) := by
    ext i j
    cases i <;> cases j <;> simp [part,mirror,parity,lm,rm]
  refine ⟨mirror E,mirror N,mirror X,z,low_iff.mpr ?_,by rw [g,a]⟩
  intro q h
  rw [g,low_iff.mp l q h]
  simp [mirror]

end SP03.Series.DiagPole
end
