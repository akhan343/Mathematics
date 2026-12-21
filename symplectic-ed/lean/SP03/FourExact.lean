module
public import SP03.FourCode

/-! Completeness at independent diagonal data for four occupied pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

variable {n : Fin 4 → Idx m} {d : Idx m → ℂ} {x y : X m}

def code (n : Fin 4 → Idx m) (x : X m) : Tag :=
  (ident (point x), fun i => bit (readV x (n i) 0))

theorem occupied (k : Nice n d (point x) (readV x)) : Occupied n x :=
  fun i e => (k.2.2.1 i).2.2.2 (congrFun e 0)

theorem compare (o : Oriented n) (a : AlgebraicIndependent ℚ d)
    (j : Nice n d (point x) (readV x)) (h : Valid d (point x) (readV x))
    (g : Occupied n y) (k : Valid d (point y) (readV y)) (w : code n x=code n y) :
    x=y := by
  have e := param_unique j.1.1 j.1.2.1 (determines o a h (occupied j) k g) (congrArg Prod.fst w)
  rw [← e] at k
  exact view_eq e (congrFun (same_frames o j h k (congrFun (congrArg Prod.snd w))))

def Part (n : Fin 4 → Idx m) (d : Idx m → ℂ) :=
  {x : X m // Occupied n x ∧ polys (rows 2 (diagonal d)) x=0}

theorem Oriented.exact (o : Oriented n) (a : AlgebraicIndependent ℚ d) :
    (Nonempty (Part n d ≃ Fin 64)) ∧ ∀ x : Part n d,
      Nice n d (point x.val) (readV x.val) ∧ Good (diagonal d) x.val ∧
        Rigid (rows 2 (diagonal d)) x.val := by
  obtain ⟨Y,h,b⟩ := o.independent a
  have inj : Function.Injective (code n ∘ Y) :=
    fun i j e => h (compare o a (b i).1 (b i).2 (occupied (b j).1) (b j).2 e)
  let f : Tag → Part n d := fun t =>
    ⟨Y t,occupied (b t).1,(good (b t).2 (b t).1).zero⟩
  have s : Function.Surjective f := by
    rintro ⟨x,p,q⟩
    rw [rows_apply,stdJ,← valid_iff] at q
    obtain ⟨i,z⟩ := inj.bijective_of_finite.2 (code n x)
    exact ⟨i,Subtype.ext (compare o a (b i).1 (b i).2 p q z)⟩
  have i : Function.Injective f := fun _ _ e => h (congrArg Subtype.val e)
  refine ⟨⟨(Equiv.ofBijective f ⟨i,s⟩).symm.trans (Fintype.equivFinOfCardEq
    (by simp [Tag,Branch]))⟩,?_⟩
  intro x
  obtain ⟨j,rfl⟩ := s x
  exact ⟨(b j).1,good (b j).2 (b j).1,rigid o.inj (b j).1 (b j).2⟩

def Large (d : Idx m → ℂ) := {x : X m // polys (rows 2 (diagonal d)) x=0 ∧
    ∃ S : SignedSelection m 4, Occupied (indices S) x}

theorem resolve (a : AlgebraicIndependent ℚ d) (S : SignedSelection m 4)
    (v : polys (rows 2 (diagonal d)) x=0) (k : Occupied (indices S) x) :
    (∀ i, readV x i ≠ 0 ↔ i ∈ selected S) ∧
    Good (diagonal d) x ∧ Rigid (rows 2 (diagonal d)) x := by
  obtain ⟨b,g⟩ := ((oriented S).exact a).2 ⟨x,k,v⟩
  refine ⟨fun i => ?_,g⟩
  rw [rows_apply,stdJ,← valid_iff] at v
  rw [← mem]
  exact ⟨fun h => by_contra fun t => h (inactive b v _ t),by rintro ⟨j,rfl⟩; exact k j⟩

theorem all_four (a : AlgebraicIndependent ℚ d) :
    Nonempty (Large d ≃ Fin (1024*m.choose 4)) := by
  let q (S : SignedSelection m 4) : Part (indices S) d ≃ Fin 64 := ((oriented S).exact a).1.some
  let A := Σ S : SignedSelection m 4, Part (indices S) d
  let f : A → Large d := fun t => ⟨t.2.val,t.2.property.2,t.1,t.2.property.1⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨S,⟨x,p,v⟩⟩ ⟨T,⟨y,k,w⟩⟩ h
      obtain rfl : x=y := congrArg Subtype.val h
      obtain rfl : S=T := by
        apply selected_injective
        ext i
        rw [← (resolve a S v p).1,← (resolve a T w k).1]
      rfl
    · rintro ⟨x,v,S,p⟩
      exact ⟨⟨S,⟨x,p,v⟩⟩,rfl⟩
  refine ⟨(Equiv.ofBijective f bij).symm.trans ((Equiv.sigmaCongrRight q).trans
    ((Equiv.sigmaEquivProd _ _).trans (Fintype.equivFinOfCardEq ?_)))⟩
  rw [Fintype.card_prod,selection_card,Fintype.card_fin]
  ring

end SP03.Series.Gauge.Slice.Four
end
