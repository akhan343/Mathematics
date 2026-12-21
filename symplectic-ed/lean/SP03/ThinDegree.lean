module
public import SP03.ThinPattern

/-! A multiplicity-preserving fourteen-parameter quotient for the rank-four degree. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}

open MvPolynomial PrimeFiber Module Compress
namespace Coordinate
abbrev Index (s : Finset (Entry m)) := ↥(s)
abbrev Ground (s : Finset (Entry m)) := FractionRing (MvPolynomial (Index s) ℚ)
def data (s : Finset (Entry m)) : Mat m (Ground s) :=
  of fun i j => if h : (i,j) ∈ s then
    algebraMap (MvPolynomial (Index s) ℚ) (Ground s) (X ⟨(i,j),h⟩) else 0

abbrev FullRing (s : Finset (Entry m)) := AlgebraAt (data s)
def measure (s : Finset (Entry m)) := finrank (Ground s) (FullRing s)

theorem dimension (s : Finset (Entry m))
    (l : ∀ D : ComplexMat m, Sample (s : Set (Entry m)) D → Module.finrank ℂ (AlgebraAt D)=edDegree m) : measure s=edDegree m := by
  obtain ⟨U,t,_⟩ := witnesses m
  let x : Index s → ℂ := fun i => flat U i.val
  have v : AlgebraicIndependent ℚ x := t.comp Subtype.val Subtype.val_injective
  have inj : Function.Injective (MvPolynomial.aeval (R:=ℚ) x).toRingHom := v
  let φ : Ground s →+* ℂ := IsFractionRing.lift inj
  have b : Sample (s : Set (Entry m)) (φ.mapMatrix (data s)) := by
    constructor
    · intro i j h
      change φ (data s i j)=0
      simp [data,show (i,j)∉s from h]
    have e : (fun i : Index s => flat (φ.mapMatrix (data s)) i.val)=x := by
      funext a
      rcases a with ⟨⟨i,j⟩,h⟩
      change φ (data s i j)=x ⟨(i,j),h⟩
      rw [data,of_apply,dite_eq_left h]
      exact (IsFractionRing.lift_algebraMap inj (X ⟨(i,j),h⟩)).trans (aeval_X _ _)
    exact e.symm ▸ v
  exact (base_dimension φ (data s)).trans (l _ b)

theorem rank_witness (s : Finset (Entry m)) (kept : ∀ i, (i,i) ∈ s) : ∃ f : Ground s →+* ℂ,
    Function.Injective (orbitMap (f.mapMatrix (data s))) := by
  let e := Fintype.equivFin (Idx m)
  let d (i) : ℂ := ((e i).val : ℂ)
  have inj : Function.Injective fun i => (d i)^2 := by
    intro i j t
    have r : (e i).val^2 = (e j).val^2 := by
      change ((e i).val : ℂ)^2 = ((e j).val : ℂ)^2 at t
      exact_mod_cast t
    exact e.injective (Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) r))
  obtain ⟨U,g,_⟩ := witnesses m
  let V : ComplexMat m := of fun i j => if (i,j)∈s then U i j else 0
  let w (t : ℂ) (i : Index s) := flat (V+t • diagonal d) i.val
  have p : ∀ i, PolyFn fun t => w t i :=
    fun i => (PolyFn.const _).add (PolyFn.var.mul (.const _))
  have z : w 0=flat U ∘ (fun i : Index s => i.val) := by
    funext i
    simp [w,V,flat]
  have inf := independent_infinite (u:=w) p (by rw [z]; exact g.comp _ Subtype.val_injective)
  have b := injective_pencil (orbitMap V) _ (diagonal_orbit inj)
  obtain ⟨t,a,h⟩ := inf.exists_notMem_finite b
  have j : Function.Injective (MvPolynomial.aeval (R:=ℚ) (w t)).toRingHom := a
  let φ : Ground s →+* ℂ := IsFractionRing.lift j
  have y : φ.mapMatrix (data s)=V+t • diagonal d := by
    ext i k
    change φ (data s i k)=_
    by_cases l : (i,k)∈s
    · rw [data,of_apply,dite_eq_left l]
      exact (IsFractionRing.lift_algebraMap j (X ⟨(i,k),l⟩)).trans (aeval_X _ _)
    have ne : i≠k := fun v => l (v ▸ kept _)
    simp [data,V,l,diagonal_apply_ne _ ne]
  refine ⟨φ,?_⟩
  rw [y,orbit_linear]
  exact not_not.mp h

theorem move_inj (s : Finset (Entry m)) (kept : ∀ i, (i,i) ∈ s) : Function.Injective (Compress.move (data s)) := by
  obtain ⟨f,b⟩ := rank_witness s kept
  intro p q h
  have e := congrArg f.mapMatrix h
  rw [movement,movement] at e
  have r := b e
  exact Prod.ext (Matrix.map_injective f.injective (congrArg Prod.fst r))
    (Matrix.map_injective f.injective (congrArg Prod.snd r))


theorem charts (s : Finset (Entry m)) (kept : ∀ i, (i,i) ∈ s) : Nonempty (Compress.Chart (data s)) := chart_exists _ (move_inj s kept)

end Coordinate

abbrev Index (m : ℕ) := Coordinate.Index (keep m)
abbrev Ground (m : ℕ) := Coordinate.Ground (keep m)
abbrev data (m : ℕ) := Coordinate.data (keep m)
abbrev FullRing (m : ℕ) := Coordinate.FullRing (keep m)
abbrev measure (m : ℕ) := Coordinate.measure (keep m)
theorem dimension (m : ℕ) : measure m=edDegree m :=
  Coordinate.dimension _ (fun _ h => (length h).2)

theorem charts (m : ℕ) : Nonempty (Compress.Chart (data m)) :=
  Coordinate.charts _ diag_kept
open Window SP03.Certificate Module Submodule

theorem two_steps {K : Type} [Field K] (U : Mat m K) (d : ℕ) (i : Entry m) :
    PrimeFiber.equations U i ∈ words (Entry m) K (d+2) := by
  let V := words (Entry m) K
  have k : V 2 ≤ V (d+2) := increasing _ (by omega : 2 ≤ d+2)
  apply k
  have j : -Matrix.J (Fin m) (PrimeFiber.Pol m K) = C.mapMatrix (std m K) := by
    rw [std,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  simp only [PrimeFiber.equations,PrimeLift.eqs,j,constMat,PrimeFiber.generic,
    RingHom.mapMatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,
    Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply]
  refine (V 2).add_mem ((V 2).sub_mem ?_ (const_mem _ _)) ((V 2).add_mem ?_ ?_)
  · refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [mul_comm]
    exact times (Submodule.sum_mem _ (fun l _ => mul_const (var_mem _) _)) _
  all_goals
    refine Submodule.sum_mem _ (fun j _ => mul_const (Submodule.sum_mem _ (fun l _ => ?_)) _)
    rw [mul_comm]
    exact times ((V 1).sub_mem (const_mem _ _) (var_mem _)) _

theorem reduced (t : Compress.Chart (data m)) :
    finrank (Ground m) t.RingOf=edDegree m := t.dimension.trans (dimension m)
theorem finite (t : Compress.Chart (data m)) : Module.Finite (Ground m) t.RingOf := by
  apply Module.finite_of_finrank_pos
  rw [reduced]
  exact (degree_bounds m).1
theorem low_degree (t : Compress.Chart (data m)) (d : ℕ) (i : Entry m) :
    t.rows i ∈ words (Reduced m) (Ground m) (d+2) :=
  t.preserve _ (two_steps _ d i)

theorem rank_four :
    Fintype.card (Index 4)=14 ∧ Fintype.card (Entry 4)=64 ∧
    Fintype.card (Reduced 4)=32 ∧ Nonempty (Compress.Chart (data 4)) ∧
    ∀ t : Compress.Chart (data 4), Module.Finite (Ground 4) t.RingOf ∧
      (∀ i, t.rows i ∈ Window.words (Reduced 4) (Ground 4) 2) ∧
      GenericCount 4 (finrank (Ground 4) t.RingOf) :=
  ⟨by rw [Fintype.card_coe,fourteen],by simp [Entry,Idx],Fintype.card_fin _,charts _,
    fun t => ⟨finite t,low_degree t 0,generic_iff_degree.mpr (reduced t).symm⟩⟩

end SP03.Series.Gauge.Plane.Pole.Thin
