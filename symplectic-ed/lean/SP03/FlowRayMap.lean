module
public import SP03.FlowPoleSeven
public import SP03.DiagPhaseTwist

/-! Transport of projective leading terms by coefficient automorphisms, and the
linear action of signs, mirror and transpose on a ray through diagonal data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge Triple
set_option maxHeartbeats 2400000
variable {U : HF} {q : ℚ} {W : M} {d : I → ℂ}

theorem Hit.map (f : ℂ ≃+* ℂ) (h : Hit U q W) :
    Hit ((Series.extend_coeff f).mapMatrix U) q (f.mapMatrix W) := by
  obtain ⟨X,c,k,l,b,v⟩ := h
  refine ⟨(extend_coeff f).mapMatrix X, f c,
    (Series.transport (extend_coeff f) _ _).mp k,?_,(map_ne_zero_iff f f.injective).mpr b,?_⟩
  · intro i j r a
    change (extend_coeff f (X i j)).coeff r=0
    rw [coeff_extend,l i j r a,map_zero]
  have a : part q ((extend_coeff f).mapMatrix X)=f.mapMatrix (part q X) :=
    Matrix.ext fun i j => coeff_extend _ (X i j) _
  rw [a,v]
  exact Matrix.ext fun i j => map_mul f c (W i j)

theorem ray_eq (d : I → ℂ) (V : M) :
    ray d V = datum (diagonal d) + parameter • datum V := by
  rw [ray,BoundaryRoute.input,step_eq]

theorem map_ray_general (f : ℂ ≃+* ℂ) (d : I → ℂ) (V : M) :
    (Series.extend_coeff f).mapMatrix (ray d V) = ray (f ∘ d) (f.mapMatrix V) := by
  have z (a : ℂ) (p : ℚ) : extend_coeff f (HahnSeries.single p a) = HahnSeries.single p (f a) := by
    ext r
    rw [coeff_extend]
    simp only [HahnSeries.coeff_single]
    split <;> simp
  ext i j : 1
  change extend_coeff f (HahnSeries.single 0 (diagonal d i j) + HahnSeries.single 1 (V i j)) =
    HahnSeries.single 0 (diagonal (f ∘ d) i j) + HahnSeries.single 1 (f (V i j))
  rw [map_add,z,z]
  by_cases h : i=j <;> simp [h]

theorem map_ray (f : ℂ ≃+* ℂ) (h : ∀ i, f (d i)=d i) (V : M) :
    (Series.extend_coeff f).mapMatrix (ray d V) = ray d (f.mapMatrix V) := by
  rw [map_ray_general,show f ∘ d = d from funext h]

theorem side_ray (o : Bool) (d : I → ℂ) (V : M) :
    side o (ray d V) = ray d (AlgBridge.turn o V) := by
  cases o
  · rfl
  change (datum (diagonal d) + mono 1 V)ᵀ=datum (diagonal d) + mono 1 Vᵀ
  rw [transpose_add,show (datum (diagonal d))ᵀ=datum (diagonal d) from
    congrArg datum (diagonal_transpose d)]
  rfl

theorem eig_ray (e : Bool) (d : I → ℂ) (V : M) :
    eig e (ray d V) = ray d (reflect e V) := by
  cases e
  · change mirror (ray d V)=ray d (mirror V)
    have z (A : M) : mirror (datum A) = datum (mirror A) :=
      (Triple.mirror_map (HahnSeries.C : ℂ →+* F) A).symm
    have a : mirror (ray d V) = mirror (datum (diagonal d)) + parameter • mirror (datum V) := by
      rw [ray_eq,mirror,mirror,mirror,Matrix.mul_add,Matrix.add_mul,← scalar_right,← scalar_left]
    rw [a,z,Triple.mirror_diag,z,ray_eq]
  rfl

theorem signs_ray (g : Mask) (d : I → ℂ) (V : M) :
    signsF g (ray d V) = ray d (signs g V) := by
  have v : D g * diagonal d * D g = diagonal d := by
    rw [D,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_right_comm,show pair g i * pair g i=1 from by cases i <;> exact mask_sq g _,one_mul]
  rw [signsF,ray_eq,Matrix.mul_add,Matrix.add_mul,← scalar_right,← scalar_left,
    ← put_mul,← put_mul,v,ray_eq,signs,put_mul,put_mul]

theorem source_ray (g : Mask) (o e : Bool) (d : I → ℂ) (V : M) :
    source g o e (ray d V) = ray d (velocity g o e V) := by
  rw [source,side_ray,eig_ray,signs_ray,velocity]

theorem Hit.map_ray (f : ℂ ≃+* ℂ) (a : ∀ i, f (d i)=d i) {V : M} (h : Hit (ray d V) q W) :
    Hit (ray d (f.mapMatrix V)) q (f.mapMatrix W) := by
  have t := h.map f
  rwa [FlowPole.map_ray f a] at t

#print axioms Hit.map
#print axioms map_ray
#print axioms source_ray

end SP03.Series.DiagPhase.FlowPole
end
