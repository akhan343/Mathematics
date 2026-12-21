module
public import SP03.PlanePieces

/-! An exact diagonal decomposition in terms of a single rank-three set. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {n : ℕ} {d : Idx m → ℂ}

def FullSupport (d : Idx m → ℂ) := {Z : Centre (diagonal d) 2 // ∀ i, Hits Z.val i}
def Piece (d : Idx m → ℂ) (n : ℕ) :=
  {Z : Centre (diagonal d) 2 // (supportOf Z.val).card=n}

theorem full_change {e : Idx m → ℂ} (a : AlgebraicIndependent ℚ d) (b : AlgebraicIndependent ℚ e) :
    Nonempty (FullSupport d ≃ FullSupport e) := by
  obtain ⟨f,t⟩ := conjugate a b
  have move {X Y : ComplexMat m} (k : f.toRingHom.mapMatrix X=Y) :
      (central (diagonal d) X ∧ X.rank=2) ↔ (central (diagonal e) Y ∧ Y.rank=2) := by
    have j : f.toRingHom.mapMatrix (diagonal d) = diagonal e := by
      rw [RingHom.mapMatrix_apply,diagonal_map (map_zero _)]
      exact congrArg diagonal (funext t)
    have u := change_centre (diagonal d) X (RingHom.id _) f.toRingHom
    rw [j,k] at u
    have v := change_centre (diagonal d) X f.toRingHom (RingHom.id _)
    rw [j,k] at v
    have r : Y.rank=X.rank := by rw [← k,RingHom.mapMatrix_apply,rank_map]
    rw [r]
    exact and_congr ⟨u,v⟩ Iff.rfl
  let g : Centre (diagonal d) 2 ≃ Centre (diagonal e) 2 :=
    Equiv.subtypeEquiv f.mapMatrix.toEquiv fun _ => move rfl
  refine ⟨Equiv.subtypeEquiv g fun z => forall_congr' fun i => ?_⟩
  change Hits z.val i ↔ Hits (f.toRingHom.mapMatrix z.val) i
  simp [Hits]

theorem two_full (a : AlgebraicIndependent ℚ d) (e : m=2) :
    Nonempty (FullSupport d ≃ Fin 12) := by
  subst m
  have c := (necessary a (by decide) (show centreCount 2 2=predicted 2 from two_centre_two)).2.self_of_nhds
  obtain ⟨k⟩ := c
  have all (z : Centre (diagonal d) 2) (i) : Hits z.val i := by
    have h := at_least_two a z.property.1 z.property.2
    have e : supportOf z.val=Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
    rw [← in_support,e]; exact Finset.mem_univ _
  let v : FullSupport d ≃ Centre (diagonal d) 2 :=
    ⟨Subtype.val,fun z => ⟨z,all z⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨v.trans k⟩

def labels (S : choices m n) := reindex S.val (choices_size S)
def listed (d : Idx m → ℂ) (S : choices m n) := FullSupport (d ∘ ii (labels S))

theorem labelled (S : choices m n) (y : listed d S) :
    supportOf (extendBy (labels S) y.val.val)=S.val := by
  ext i
  rw [in_support,← ran_reindex S.val (choices_size S)]
  constructor
  · exact no_other (labels S)
  · rintro ⟨j,rfl⟩
    exact (restrict_hit (labels S) j _).mpr (y.property j)

theorem all_pieces (n : ℕ) (a : AlgebraicIndependent ℚ d) :
    Nonempty (Piece d n ≃ (Σ S : choices m n, listed d S)) := by
  let I := Σ S : choices m n, listed d S
  let g : I → Piece d n := fun ⟨S,y⟩ =>
    ⟨⟨extendBy (labels S) y.val.val,(centre_iff _ _).mpr y.val.property.1,
      (extend_rank _ _).trans y.val.property.2⟩,by rw [labelled,choices_size]⟩
  have inj : Function.Injective g := by
    rintro ⟨S,y⟩ ⟨T,z⟩ e
    have h : extendBy (labels S) y.val.val=extendBy (labels T) z.val.val :=
      congrArg (fun t => t.val.val) e
    have w : S=T := Subtype.ext (by rw [← labelled S y,h,labelled T z])
    subst T
    obtain rfl : y=z := Subtype.ext (Subtype.ext (extend_inj _ h))
    rfl
  have sur : Function.Surjective g := by
    rintro ⟨X,t⟩
    let S : choices m n := ⟨supportOf X.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,t⟩⟩
    have b (i) : Hits X.val i ↔ i ∈ Set.range (labels S) :=
      (in_support X.val i).symm.trans (ran_reindex S.val (choices_size S) i).symm
    obtain ⟨Y,k⟩ := support_cut (labels S) a X.property.1 X.property.2 (fun i => (b i).mp)
    have y : ∀ i, Hits Y.val i := by
      intro i
      rw [← restrict_hit (labels S) i,k,b]
      exact ⟨i,rfl⟩
    exact ⟨⟨S,⟨Y,y⟩⟩,Subtype.ext (Subtype.ext k)⟩
  exact ⟨(Equiv.ofBijective g ⟨inj,sur⟩).symm⟩

theorem piece_equiv {T : Type} (a : AlgebraicIndependent ℚ d)
    (k : ∀ e : Idx n → ℂ, AlgebraicIndependent ℚ e → Nonempty (FullSupport e ≃ T)) :
    Nonempty (Piece d n ≃ (choices m n × T)) := by
  obtain ⟨v⟩ := all_pieces n a
  exact ⟨v.trans ((Equiv.sigmaCongrRight (fun S => (k _ (a.comp _ (ii_inj (labels S)))).some)).trans
    (Equiv.sigmaEquivProd _ _))⟩

end SP03.Series.Gauge.Plane
end

