module
public import SP03.PlaneSupport

/-! A common independent diagonal receives all regular lifts on every prescribed support. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open PrimeFiber
variable {m n : ℕ} {ι : Type}

def WithRows (d : Idx m → ℂ) (X : ComplexMat m) (S : Finset (Fin m)) : Prop :=
  (∃ E x, Witness E (diagonal d) x ∧ Z x=X) ∧ ∀ i, Hits X i ↔ i ∈ S

def Supplies (n c : ℕ) : Prop :=
  ∀ {m} {d : Idx m → ℂ}, AlgebraicIndependent ℚ d → ∀ S : choices m n,
  ∃ W : Fin c → ComplexMat m, Function.Injective W ∧ ∀ i, WithRows d (W i) S.val

theorem provide {c : ℕ} (a : Idx n → Fp) (X : Fin c → State n Quad)
    (s : ∀ i, Simple (fstA (X i)) (diagonal (algebraMap Fp Quad ∘ a)) (X i))
    (v : ∀ i, valid (X i)=true) (t : Function.Injective (fun i => Z (X i))) :
    Supplies n c := by
  intro m d independent S
  let order : Fin n ≃ ↥S.val :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,choices_size])).symm
  let f : Fin n ↪ Fin m :=
    ⟨fun i => (order i).val,fun _ _ e => order.injective (Subtype.ext e)⟩
  have range (i : Fin m) : i ∈ Set.range f ↔ i ∈ S.val := by
    constructor
    · rintro ⟨l,rfl⟩; exact (order l).property
    · intro h
      obtain ⟨j,b⟩ := order.surjective ⟨i,h⟩
      exact ⟨j,congrArg Subtype.val b⟩
  let u := Function.extend (ii f) a (fun _ => 0)
  obtain ⟨y,j₀,g₀,inj,p,r⟩ := Triple.lift_data u
  obtain ⟨g,ha⟩ := residue_extension g₀
  obtain ⟨σ,l⟩ := conjugate p independent
  let j := σ.toRingHom.comp j₀
  have ji : Function.Injective j := σ.injective.comp inj
  have jd : (diagonal y).map j=diagonal d := by
    rw [diagonal_map (map_zero j)]
    exact congrArg diagonal (funext l)
  have w : (red 103 ∘ y) ∘ ii f = g ∘ (algebraMap Fp Quad ∘ a) := by
    funext i
    simp only [Function.comp_apply,r,ha,u,(ii_inj f).extend_apply]
  have off (i) (b : i ∉ Set.range (ii f)) : red 103 (y i)=0 := by
    rw [r,show u i=0 from Function.extend_apply' _ _ _ b,map_zero]
  choose E q re good using fun i => lifted g y w off (s i) (v i)
  let H i := carry (slot f D) (q i)
  refine ⟨fun i => Z (j ∘ H i),?_,fun i => ?_⟩
  · intro i k h
    change Z (j ∘ H i)=Z (j ∘ H k) at h
    rw [← Z_map,← Z_map] at h
    have l : Z (H i)=Z (H k) := Matrix.map_injective ji h
    have e := congrArg (red 103).mapMatrix (carry_inj f l)
    rw [Z_map,Z_map,re,re,← Z_map,← Z_map] at e
    exact t (Matrix.map_injective g.injective e)
  · have b := (good i).map j ji
    rw [jd] at b
    exact ⟨⟨_,_,b,rfl⟩,fun k => (b.rows k).trans
      ((support f g (re i) (v i) j ji k).trans (range k))⟩

end SP03.Series.Gauge.Plane
end

