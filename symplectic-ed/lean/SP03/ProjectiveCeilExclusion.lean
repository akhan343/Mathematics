module
public import SP03.ProjectiveCeilRank
public import SP03.ConeCriterion
public import SP03.JointBridgePole

/-! Unconditional pole exclusion for the checked projective orbits.
The residue field in this file is for a separate 1009-adic place on the
complex coefficients. It is unrelated to the order of the Hahn pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.ProjectiveCeil
open Matrix PrimeFiber Gauge.Plane.Pole Gauge.Plane.Pole.Cut Polar.Chart
set_option maxHeartbeats 1600000

abbrev IntegerRing := O 1009
abbrev Residue := k 1009
abbrev FieldAt := ℂ_[1009]
noncomputable def embed : Base →+* Residue := by
  let := characteristic 1009
  exact ZMod.castHom (dvd_refl 1009) _

variable {d : Idx 4 → ℂ} {g : ℂ ≃+* FieldAt} {W : ComplexMat 4}
  {B : Mat 4 IntegerRing} {x : FieldAt} {U Z : Mat 4 F} {q : ℚ}

theorem clean_up (n : x ≠ 0) (s : g.toRingHom.mapMatrix W = x • (inc 1009).mapMatrix B)
    (r : Listed embed ((red 1009).mapMatrix B)) : Clean W ∧ Clean Wᵀ := by
  obtain ⟨l,t⟩ := listed_clean r
  refine ⟨separate g n s l, separate (B:=Bᵀ) g n ?_ t⟩
  exact (congrArg Matrix.transpose s).trans (transpose_smul _ _)

/-- Even a pole over a non-straight deformation cannot specialize to any
of the six checked orbits, at any choice of the auxiliary place. -/
theorem excludes (a : AlgebraicIndependent ℚ d) (b : over (diagonal d) U)
    (c : critical U Z) (k : q < 0) (l : low q Z) (w : part q Z ≠ 0)
    (n : x ≠ 0) (s : g.toRingHom.mapMatrix (part q Z) = x • (inc 1009).mapMatrix B) :
    ¬ Listed embed ((red 1009).mapMatrix B) := by
  intro r
  obtain ⟨t,u⟩ := clean_up n s r
  obtain ⟨v,h,j⟩ := regular t u (Ray.first_central c b.1 l k k)
  exact w (Polar.excluded (Polar.diagonal_gram a) b.2
    (Polar.of_critical c b.1) l rfl k v h j)

/-- An actual projective reduction at the chosen integer diagonal. -/
theorem residual_direction (a : AlgebraicIndependent ℚ d) (b : over (diagonal d) U)
    (c : critical U Z) (k : q < 0) (l : low q Z) (w : part q Z ≠ 0) :
    ∃ (g : ℂ ≃+* FieldAt) (T B : Mat 4 IntegerRing) (x : FieldAt),
      g.toRingHom.mapMatrix (diagonal d) = (inc 1009).mapMatrix T ∧
      (red 1009).mapMatrix T = liftZ witness Residue ∧
      x ≠ 0 ∧ g.toRingHom.mapMatrix (part q Z) = x • (inc 1009).mapMatrix B ∧
      Cone JointBridge.diagonalSet (liftZ witness Residue) ((red 1009).mapMatrix B) ∧
      (red 1009).mapMatrix B ≠ 0 ∧ ¬ Listed embed ((red 1009).mapMatrix B) := by
  have v (i j) (n : (i,j)∉JointBridge.diagonalSet) : witness i j=0 := diagonal_apply_ne _ n
  obtain ⟨g,T,u,y⟩ := place 1009 (JointBridge.diagonal_sample a) witness v
  have ne : g.toRingHom.mapMatrix (part q Z) ≠ 0 := fun r =>
    w (Matrix.map_injective g.injective (r.trans (map_zero g.toRingHom.mapMatrix).symm))
  obtain ⟨i,j,B,n,t,s⟩ := PrimeFiber.normalize ne
  refine ⟨g,T,B,_,u,y,n,s,?_,?_,excludes a b c k l w n s⟩
  · obtain ⟨f⟩ := complex_model
    have p := critical_zero_diagonal a ((transport f _ _).mp c) l k.ne b
    have left := Ray.first_orth c b.1 l
    have right := Ray.first_orth (transpose_branch c) b.1.tr l.tr
    rw [b.2] at left
    rw [part_transpose,part_transpose,b.2] at right
    have v' : Cone JointBridge.diagonalSet (diagonal d) (part q Z) :=
      from_direction (Ray.first_central c b.1 l k k) left right
        (fun i j h => by rw [show i=j from h]; exact p _)
    have m := v'.map g.toRingHom
    rw [u,s] at m
    have r := (Cut.reflect (inc 1009) Subtype.val_injective (descaling n m)).map (red 1009)
    rwa [y] at r
  · intro e
    have z : red 1009 (B i j) = 0 := congrArg (fun Y => Y i j) e
    rw [t,map_one] at z
    exact one_ne_zero z

#print axioms excludes
#print axioms residual_direction
end SP03.Series.ProjectiveCeil
end
