module
public import SP03.DiagLossInitial

/-! An escape test from just the coefficients below the order of perturbation of a scalar critical value. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open BoundaryRoute
variable {d : Idx m → ℂ} {Y X : Mat m F} {p : ℚ}

abbrev Directions (m : ℕ) := Idx m → Idx m → Derivation ℚ ℂ ℂ

def Tests (δ : Directions m) (d : Idx m → ℂ) (V : ComplexMat m) :=
  ∀ i j, (∀ k, δ i j (d k) = 0) ∧ md (δ i j) V = Matrix.single i j 1

theorem tests_exist (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    ∃ δ, Tests δ d V := by
  choose δ f r using fun i j => BoundaryRoute.vary h (Matrix.single i j 1)
  exact ⟨δ,fun i j => ⟨f i j,r i j⟩⟩

def stationary (δ : Directions m) (p : ℚ) (z : F) :=
  ∀ r : ℚ, r < p → ∀ i j, δ i j (z.coeff r) = 0

theorem stationary_iff {δ : Directions m} (t : Tests δ d (part p Y))
    (c : critical (BoundaryRoute.input d Y) X) (b : low p Y) (v : 0<p) :
    stationary δ p (value (BoundaryRoute.input d Y) X) ↔ low 0 X := by
  refine ⟨fun h => ?_,fun l r u i j => ?_⟩
  · by_contra a
    have n : X ≠ 0 := by
      rintro rfl
      exact a (fun _ _ _ _ => HahnSeries.coeff_zero)
    obtain ⟨q,l,w⟩ := leading n
    have k : q < 0 := lt_of_not_ge fun e => a (l.mono e)
    apply w
    refine Matrix.ext fun i j => ?_
    have e := recover_entry c b v l k _ (t i j).1 (t i j).2
    rw [h (q+p) (by linarith)] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have z : r-p<0 := by linarith
  have e := recover_entry c b v (l.mono z.le) z _ (t i j).1 (t i j).2
  rwa [sub_add_cancel,low_iff.mp l _ z,Matrix.zero_apply,mul_zero] at e

theorem correspondence {g : F ≃+* ℂ} (a : AlgebraicIndependent ℚ (flat (g.mapMatrix U)))
    (φ : DataField m →+* F) (r : ∀ i, φ (dataVar m i) = U i.1 i.2) (z : F) :
    ((distanceEliminant m).map φ).IsRoot z ↔ ∃! X, critical U X ∧ value U X = z := by
  have u : ∀ i, (g.toRingHom.comp φ) (dataVar m i) = flat (g.mapMatrix U) i :=
    fun i => congrArg g (r i)
  have k := (independent_values a _ u).2 (g z)
  change ((distanceEliminant m).map (g.toRingHom.comp φ)).IsRoot (g.toRingHom z) ↔
      ∃! X, critical (g.mapMatrix U) X ∧ value (g.mapMatrix U) X = g z at k
  rw [Polynomial.IsRoot.def,← Polynomial.map_map,Polynomial.eval_map_apply,
    map_eq_zero_iff g.toRingHom g.injective,← Polynomial.IsRoot.def] at k
  rw [k]
  have l (X : Mat m F) : critical U X ∧ value U X = z ↔
      critical (g.mapMatrix U) (g.mapMatrix X) ∧ value (g.mapMatrix U) (g.mapMatrix X) = g z := by
    rw [transport g]
    have e : g (value U X) = value (g.mapMatrix U) (g.mapMatrix X) :=
      value_change g.toRingHom _ _
    rw [← e,g.injective.eq_iff]
  exact (Equiv.existsUnique_congr g.mapMatrix.toEquiv l).symm

abbrev Moving (δ : Directions m) (p : ℚ) (φ : DataField m →+* F) :=
  {z // ((distanceEliminant m).map φ).IsRoot z ∧ ¬stationary δ p z}

theorem moving_equiv {δ : Directions m} (t : Tests δ d (part p Y))
    (j : low p Y) (v : 0<p)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (φ : DataField m →+* F)
    (r : ∀ i, φ (dataVar m i) = BoundaryRoute.input d Y i.1 i.2) :
    Nonempty (Esc (BoundaryRoute.input d Y) ≃ Moving δ p φ) := by
  obtain ⟨g⟩ := complex_model
  have k := correspondence (independent_input g j h) φ r
  let W := BoundaryRoute.input d Y
  let f (x : Esc W) : Moving δ p φ := ⟨value W x.val.val,
    by
      have n := value_root (U:=g.mapMatrix W) (g.toRingHom.comp φ)
        (fun i => congrArg g (r i)) ((transport g _ _).mp x.val.property)
        (eliminant_identity m)
      have e : g.toRingHom (value W x.val.val) =
          value (g.mapMatrix W) (g.mapMatrix x.val.val) := value_change g.toRingHom _ _
      rw [Polynomial.IsRoot.def,← Polynomial.map_map,← e,Polynomial.eval_map_apply,
        map_eq_zero_iff g.toRingHom g.injective] at n
      exact n,
    fun e => x.property ((stationary_iff t x.val.property j v).mp e)⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact ((k _).mp (f y).property.1).unique
      ⟨x.val.property,congrArg Subtype.val e⟩ ⟨y.val.property,rfl⟩
  intro z
  obtain ⟨X,⟨c,e⟩,_⟩ := (k _).mp z.property.1
  exact ⟨⟨⟨X,c⟩,fun b => z.property.2 (e ▸ (stationary_iff t c j v).mpr b)⟩,Subtype.ext e⟩

theorem length_add_moving (f : Finite (Triple.Census.Fiber d)) {δ : Directions m}
    (t : Tests δ d (part p Y)) (j : low p Y) (v : 0<p)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (φ : DataField m →+* F)
    (r : ∀ i, φ (dataVar m i) = BoundaryRoute.input d Y i.1 i.2) :
    Module.finrank ℂ (AlgebraAt (diagonal d)) + Nat.card (Moving δ p φ) = edDegree m := by
  obtain ⟨e⟩ := moving_equiv t j v h φ r
  rw [← Nat.card_congr e]
  exact count_input f j v h

end SP03.Series.DiagonalLoss
end
