module
public import SP03.JointBridgeSigned

/-! Signed symmetry is impossible even on a nonzero initial pole term. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JointBridge
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {r s d : Idx m → ℂ} {ε : ℂ}

theorem Phase.map (a : Phase r ε) (f : ℂ →+* ℂ) : Phase (f ∘ r) (f ε) := by
  constructor
  · rcases a.sign with h|h <;> simp [h]
  · intro i; simp only [Function.comp_apply,← map_mul,a.square]
  · intro i; simp only [Function.comp_apply,← map_mul,a.sympl,map_one]

theorem Phase.series (a : Phase r ε) {X U : Mat m F} (c : critical U X) :
    critical (datum (diagonal r)*U) (datum (diagonal r)*X) := by
  obtain ⟨f⟩ := complex_model
  have w : f.mapMatrix (datum (diagonal r))=diagonal (constantEmbedding f ∘ r) := by
    ext i j
    change constantEmbedding f (diagonal _ i j)=_
    by_cases z : i=j
    · subst j; rw [diagonal_apply_eq,diagonal_apply_eq]; rfl
    · rw [diagonal_apply_ne _ z,diagonal_apply_ne _ z,map_zero]
  have h := (a.map (constantEmbedding f)).transfer ((Series.transport f _ _).mp c)
  rw [Series.transport f]
  rw [← w] at h
  simpa only [map_mul] using h

variable {r d : Idx 4 → ℂ} {U X : Mat 4 F}

theorem Phase.exclusion (a : Phase r ε) (k : AlgebraicIndependent ℚ d)
    (c : critical U X) (b : over (diagonal d) U) {q : ℚ} (z : q<0) (l : low q X)
    (s : (diagonal r * part q X)ᵀ=diagonal r * part q X) : part q X=0 := by
  have j : over (diagonal (rotate r d)) (datum (diagonal r)*U) := by
    refine ⟨(datum_low _).left b.1,?_⟩
    rw [left_part (datum_low _) b.1,part_data,b.2,diagonal_mul_diagonal]
    rfl
  have t : part q (datum (diagonal r)*X) = diagonal r * part q X := by
    rw [left_part (datum_low _) l,part_data]
  have h := asymmetric_leading (a.indep k) (a.series c) j z ((datum_low _).left l) (by rw [t,s])
  rw [t] at h
  rw [← a.inverse (part q X),h,Matrix.mul_zero]

theorem Phase.integral (a : Phase r ε) (k : AlgebraicIndependent ℚ d)
    (c : critical U X) (b : over (diagonal d) U)
    (s : (datum (diagonal r)*X)ᵀ=datum (diagonal r)*X) : low 0 X := by
  by_contra e
  have h : X≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading h
  have z : q<0 := lt_of_not_ge fun u => e (l.mono u)
  apply n (a.exclusion k c b z l ?_)
  rw [← part_data (diagonal r),← left_part (datum_low _) l,← part_transpose,s]

end SP03.Series.JointBridge
