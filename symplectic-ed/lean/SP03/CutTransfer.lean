module
public import SP03.CutRing

/-! Projective reduction at one prime excludes poles on the affine coordinate family. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
open PrimeFiber PrimeLift Compress
variable {R T : Type} [CommRing R] [CommRing T] {S : Set (Entry m)}


variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {A Z : Mat m K}

theorem descaling {x : K} (e : x ≠ 0) (c : Cone S A (x • Z)) : Cone S A Z := by
  have q (Y : Mat m K) (r : quadratic (x • Y)=0) : quadratic Y=0 := by
    have h : (x*x) • quadratic Y=0 := by
      simpa only [quadratic,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
        smul_add,smul_sub,mul_smul] using r
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero e e)
  have u (A Y : Mat m K) (r : linear A (x • Y)=0) : linear A Y=0 := by
    have h : x • linear A Y=0 := by
      simpa only [linear,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub] using r
    exact (smul_eq_zero.mp h).resolve_left e
  obtain ⟨h,f,b,g,l⟩ := c
  rw [transpose_smul] at f g
  exact ⟨q _ h,q _ f,u _ _ b,u _ _ g,
    fun i j a => (mul_eq_zero.mp (show x * Z i j=0 from l i j a)).resolve_left e⟩

def liftZ (A : Mat m ℤ) (R : Type) [CommRing R] : Mat m R := (Int.castRingHom R).mapMatrix A

theorem lift_map (A : Mat m ℤ) (f : R →+* T) :
    f.mapMatrix (liftZ A R)=liftZ A T := by
  ext i j
  exact map_intCast f (A i j)

def Test (p : ℕ) [Fact p.Prime] (S : Set (Entry m)) (A : Mat m ℤ) :=
  ∀ Z, Cone S (liftZ A (k p)) Z → Z=0

theorem projective {U : Mat m ℤ} (t : Test p S U) : ClearAt S (liftZ U ℂ) := by
  intro Y c a b z
  obtain ⟨f⟩ := complex_iso p
  have g := (from_direction c a b z).map f.symm.toRingHom
  rw [lift_map] at g
  by_contra n
  have ne : f.symm.toRingHom.mapMatrix Y≠0 :=
    fun e => n (Matrix.map_injective f.symm.injective
      (e.trans (map_zero f.symm.toRingHom.mapMatrix).symm))
  obtain ⟨i,j,H,u,w,e⟩ := PrimeFiber.normalize ne
  rw [e] at g
  have h : Cone S (liftZ U (O p)) H :=
    reflect (inc p) Subtype.val_injective (by rw [lift_map]; exact descaling u g)
  have v := h.map (red p)
  rw [lift_map] at v
  have q : red p (H i j)=0 := congrArg (fun B => B i j) (t _ v)
  rw [w,map_one] at q
  exact one_ne_zero q

theorem length {U : Mat m ℤ} (t : Test p S U) (s : ∀ i j, (i,j)∉S → U i j=0)
    {D : ComplexMat m} (h : Sample S D) :
    Module.Finite ℂ (AlgebraAt D) ∧ Module.finrank ℂ (AlgebraAt D)=edDegree m := by
  refine coordinate_specialization h (projective t) ?_
  intro i j e
  exact (congrArg (Int.castRingHom ℂ) (s i j e)).trans (map_zero _)

end SP03.Series.Gauge.Plane.Pole.Cut
