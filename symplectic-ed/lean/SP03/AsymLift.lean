module
public import SP03.AsymSymmetry
public import SP03.Asym0
public import SP03.Asym1
public import SP03.Asym2
public import SP03.Asym3

/-! Lift the four witnesses together and preserve their distinguishing entries. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Asym
open Matrix PrimeLift PrimeFiber Matching

def starts : Fin 4 → Point := ![seed0,seed1,seed2,seed3]
theorem start_simple (i : Fin 4) : Simple datum (starts i) := by
  fin_cases i
  · exact simple0
  · exact simple1
  · exact simple2
  · exact simple3

theorem start_inj : Function.Injective (fun i => starts i first first) := by
  intro i j
  exact (show ∀ i j, starts i first first=starts j first first → i=j by decide +kernel) i j

abbrev Shape {R : Type} [CommRing R] (X : Mat 3 R) :=
  (∀ j, X first (top j) ≠ 0 ∧ X (top j) first ≠ 0) ∧
  X first (bot 0) ≠ 0 ∧ X (bot 0) first ≠ 0 ∧
  X first (top 0)^2 ≠ X (top 0) first ^ 2

set_option maxHeartbeats 2000000 in
theorem start_shape : ∀ i, Shape (starts i) := by decide +kernel

theorem independent :
    ∃ d : D, AlgebraicIndependent ℚ d ∧ ∃ Z : Fin 4 → ComplexMat 3,
      Function.Injective (fun i => Z i first first) ∧ ∀ i, Good d (Z i) ∧ Shape (Z i) := by
  obtain ⟨u,j,g,inj,a,r⟩ := lift_data data
  have eq : (red prime).mapMatrix (diagonal u) = g.mapMatrix datum := by
    rw [datum,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,diagonal_map (map_zero _),
      diagonal_map (map_zero _),funext r]
  have se (i) : Simple ((red prime).mapMatrix (diagonal u)) (g.mapMatrix (starts i)) := by
    rw [eq]
    exact map_simple _ g.injective (start_simple i)
  choose X res using fun i =>
    (full_lift (U:=diagonal u) (X:=g.mapMatrix (starts i)) (se i)).exists
  let Z i := j.mapMatrix (X i)
  have tr (i) (k l : I) : red prime (X i k l) = g (starts i k l) :=
    congrArg (fun A : Mat 3 (PrimeFiber.k prime) => A k l) (res i).1
  refine ⟨_,a,Z,?_,fun i => ?_⟩
  · intro i l h
    have e : X i first first = X l first first := inj h
    apply start_inj
    apply g.injective
    change g (starts i first first) = g (starts l first first)
    rw [← tr,← tr,e]
  have det : (jac ((red prime).mapMatrix (diagonal u)) ((red prime).mapMatrix (X i))).det ≠ 0 := by
    rw [(res i).1]; exact (se i).2
  have sj := map_simple j inj (U:=diagonal u) (X:=X i) ⟨(res i).2,nonzero_det _ det⟩
  have q : j.mapMatrix (diagonal u)=diagonal (j ∘ u) := diagonal_map (map_zero j)
  rw [q] at sj
  have nz {k l : I} (s : starts i k l ≠ 0) : Z i k l ≠ 0 := by
    intro z
    have v : X i k l = 0 := inj (z.trans (map_zero j).symm)
    exact s (g.injective (by rw [← tr,v,map_zero,map_zero]))
  obtain ⟨w,b,c,v⟩ := start_shape i
  refine ⟨complex_point sj,fun k => ⟨nz (w k).1,nz (w k).2⟩,nz b,nz c,?_⟩
  change j (X i first (top 0))^2 ≠ j (X i (top 0) first)^2
  rw [← map_pow,← map_pow]
  intro h
  apply v
  apply g.injective
  rw [map_pow,map_pow,← tr,← tr,← map_pow,← map_pow,inj h]

theorem four {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 4 → ComplexMat 3, Function.Injective (fun i => Z i first first) ∧
      ∀ i, Good d (Z i) ∧ Shape (Z i) := by
  obtain ⟨u,v,X,l,h⟩ := independent
  obtain ⟨f,e⟩ := Series.conjugate v a
  refine ⟨fun i => (X i).map f,f.injective.comp l,fun i => ⟨transfer f e (h i).1,?_⟩⟩
  simpa only [Shape,Matrix.map_apply,ne_eq,map_eq_zero_iff f f.injective,
    ← map_pow,f.injective.eq_iff] using (h i).2

end SP03.Triple.Asym
