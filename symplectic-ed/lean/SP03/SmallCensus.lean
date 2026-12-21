module
public import SP03.SmallMultiplicity
public import SP03.SmallSlope

/-! A comparison of the entire finite part of the critical fiber with
one complex polynomial system, with multiplicity at every algebraic level. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Ray Polynomial
open scoped Polynomial.Bivariate

variable {m : ℕ} {U Z : ComplexMat m} {P : ℂ[X][Y]}

abbrev Entire (U : ComplexMat m) := {X // critical (scale (datum U)) X}
abbrev Bounded (U : ComplexMat m) := {x : Entire U // low 0 x.val}
abbrev Escaping (U : ComplexMat m) := {x : Entire U // ¬low 0 x.val}
abbrev Limits (U : ComplexMat m) := {Z // Stationary U Z}

def specializeMatrix (U : ComplexMat m) (x : Bounded U) : Limits U :=
  ⟨flipJ (part 0 x.val.val),residue_stationary
    (X:=flipJ x.val.val) ⟨x.property.flip,part_flip x.property⟩
    (by rw [flip_flip]; exact x.val.property)⟩

theorem exactly (a : AlgebraicIndependent ℚ (flat U)) :
    Function.Bijective (specializeMatrix U) := by
  constructor
  · intro x y h
    have k : flipJ (part 0 y.val.val)=flipJ (part 0 x.val.val) := congrArg Subtype.val h.symm
    have f := mixed_lift a (specializeMatrix U x).property
    have g : flipJ x.val.val = flipJ y.val.val :=
      f.unique ⟨⟨x.property.flip,part_flip x.property⟩,by rw [flip_flip]; exact x.val.property⟩
        ⟨⟨y.property.flip,(part_flip y.property).trans k⟩,by rw [flip_flip]; exact y.val.property⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa only [flip_flip] using congrArg flipJ g
  rintro ⟨Z,h⟩
  obtain ⟨X,x,c⟩ := (mixed_lift a h).exists
  refine ⟨⟨⟨flipJ X,c⟩,x.1.flip⟩,Subtype.ext ?_⟩
  change flipJ (part 0 (flipJ X))=Z
  rw [part_flip x.1,x.2,flip_flip]

def census (a : AlgebraicIndependent ℚ (flat U)) : Bounded U ≃ Limits U :=
  Equiv.ofBijective _ (exactly a)

theorem size (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (Entire U ≃ Fin (edDegree m)) := by
  obtain ⟨P,b⟩ := exists_pencil a
  obtain ⟨v,_⟩ := at_zero a b
  exact ⟨v.symm⟩

theorem finite_limits (a : AlgebraicIndependent ℚ (flat U)) : Finite (Limits U) := by
  obtain ⟨v⟩ := size a
  let := Fintype.ofEquiv _ v.symm
  exact Finite.of_surjective _ (exactly a).2

theorem total (a : AlgebraicIndependent ℚ (flat U)) :
    Nat.card (Limits U) + Nat.card (Escaping U) = edDegree m := by
  classical
  obtain ⟨v⟩ := size a
  let := Fintype.ofEquiv _ v.symm
  have k : Bounded U ⊕ Escaping U ≃ Fin (edDegree m) :=
    (Equiv.sumCompl (fun x : Entire U => low 0 x.val)).trans v
  rw [← Nat.card_congr (census a),← Nat.card_sum,Nat.card_congr k,Nat.card_fin]

def score (Z : ComplexMat m) := ((flipJ Z)ᵀ * flipJ Z).trace

theorem score_eq (a : AlgebraicIndependent ℚ (flat U)) (x : Bounded U) :
    score (census a x).val = (value (scale (datum U)) x.val.val).coeff 0 := by
  rw [bounded_price _ x.property]
  change ((flipJ (flipJ (part 0 x.val.val)))ᵀ * flipJ (flipJ (part 0 x.val.val))).trace=_
  rw [flip_flip]

theorem mult_level (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P)
    {z : ℂ} (k : IsAlgebraic ℚ z) :
    rootMultiplicity z (P.map (evalRingHom 0)) =
      Nat.card {x : Limits U // score x.val=z} := by
  obtain ⟨v,p⟩ := at_zero a b
  rw [p,mult_product]
  let Fz := {i // (value (scale (datum U)) (v i).val).coeff 0=z}
  have w (i : Fz) : low 0 (v i.val).val := by
    have t : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
    apply (bounded_iff (v i.val).property t (by norm_num)
      (by rwa [scale,shrinking_data,part_mono])).mpr
    rw [i.property]; exact k
  let f : Fz → {x : Limits U // score x.val=z} := fun i =>
    ⟨census a ⟨v i.val,w i⟩,(score_eq a _).trans i.property⟩
  have g : Function.Bijective f := by
    constructor
    · intro i j h
      have p' := (census a).injective (congrArg Subtype.val h)
      exact Subtype.ext (v.injective (congrArg Subtype.val p'))
    rintro ⟨x,y⟩
    obtain ⟨d,rfl⟩ := (census a).surjective x
    obtain ⟨i,t⟩ := v.surjective d.val
    rw [score_eq a d] at y
    refine ⟨⟨i,by rw [t]; exact y⟩,Subtype.ext (congrArg (census a) (Subtype.ext ?_))⟩
    exact t
  exact Nat.card_congr (Equiv.ofBijective f g)

end SP03.Series.Small
end
