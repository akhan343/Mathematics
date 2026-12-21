module
public import SP03.FourSeeds

/-! A quartic family of generic central points, with the full symmetry factor. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

def order (S : SignedSelection m 4) : Fin 4 ≃ ↥(selected S) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,selected_card])).symm

def indices (S : SignedSelection m 4) (i : Fin 4) := (order S i).val

theorem mem (S : SignedSelection m 4) (i : Idx m) :
    i ∈ Set.range (indices S) ↔ i ∈ selected S := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (order S j).property
  · intro k
    obtain ⟨j,t⟩ := (order S).surjective ⟨i,k⟩
    exact ⟨j,congrArg Subtype.val t⟩

theorem oriented (S : SignedSelection m 4) : Oriented (indices S) := by
  refine ⟨fun _ _ e => (order S).injective (Subtype.ext e),?_⟩
  intro i h
  have v := (mem S _).mp h
  have b : indices S i ∈ selected S := (order S i).property
  have l := selected_iso S
  generalize indices S i = j at v b
  cases j with
  | inl j => exact l j b v
  | inr j => exact l j v b

theorem support {S : SignedSelection m 4} {d : Idx m → ℂ} {x : X m}
    (k : Nice (indices S) d (point x) (readV x)) (v : Valid d (point x) (readV x))
    (i : Idx m) : i ∈ selected S ↔ readV x i 0 ≠ 0 := by
  rw [← mem]
  constructor
  · rintro ⟨j,rfl⟩
    exact (k.2.2.1 j).2.2.2
  · intro e
    by_contra h
    exact e (congrFun (inactive k v i h) _)

abbrev Index (m : ℕ) := SignedSelection m 4 × Tag

theorem diagonal_list {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d) :
    ∃ x : Index m → X m, Function.Injective x ∧
      ∀ i, Good (diagonal d) (x i) ∧ Clear (x i) ∧ Rigid (rows 2 (diagonal d)) (x i) := by
  choose X h b using fun S : SignedSelection m 4 => (oriented S).independent a
  refine ⟨fun z => X z.1 z.2,?_,?_⟩
  · rintro ⟨S,u⟩ ⟨T,v⟩ e
    change X S u=X T v at e
    obtain rfl : S=T := by
      apply selected_injective
      ext i
      rw [support (b S u).1 (b S u).2,support (b T v).1 (b T v).2,e]
    exact Prod.ext rfl (h _ e)
  · rintro ⟨S,u⟩
    obtain ⟨k,v⟩ := b S u
    exact ⟨good v k,k.1,rigid (oriented S).inj k v⟩

theorem lower (m : ℕ) : 128*m.choose 4 ≤ centreCount m 2 := by
  by_cases t : 2 ≤ m
  · obtain ⟨d,a,_,_⟩ := independent_on_open (P:=fun _ : Idx m → ℂ => True)
      ⟨1,one_ne_zero,fun _ _ => trivial⟩
    obtain ⟨x,h,b⟩ := diagonal_list a
    obtain ⟨e,y,g,u,c⟩ := deform matrixOf (fun i j => by simp [matrixOf]; fun_prop)
      (flat (diagonal d)) x h (fun i => (b i).1.zero) (fun i => (b i).2.2)
      (fun _ x => Clear x)
      (fun i => (continuous_snd.tendsto _).eventually (clear_near (b i).2.1))
    have s : AlgebraicIndependent ℚ (flat (matrixOf e)) := g
    obtain ⟨q⟩ := count t s
    let l : Index m → Roots 2 (matrixOf e) := fun i => ⟨y i,clear_good (c i).1 (c i).2⟩
    have j : Function.Injective l := fun _ _ z => u (congrArg Subtype.val z)
    have k := Fintype.card_le_of_injective _ (q.injective.comp j)
    rw [Fintype.card_prod,selection_card,Fintype.card_fin,
      show Fintype.card Tag=64 by simp [Tag,Branch]] at k
    norm_num [Nat.factorial] at k
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 4),mul_zero]
    exact Nat.zero_le _

theorem quartic (h : 2 ≤ m) :
    128*m.choose 4 ≤ centreCount m 2 ∧ centreCount m 2 ≤ 8192*m^4 := ⟨lower _,rank_two h⟩

theorem four :
    128 ≤ centreCount 4 2 ∧ centreCount 4 2 ≤ 2097152 := by
  simpa using quartic (show 2 ≤ 4 by decide)

end SP03.Series.Gauge.Slice.Four
end
