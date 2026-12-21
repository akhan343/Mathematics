module
public import SP03.DiagonalNear

/-! Signed coordinate subsets of the symplectic basis. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Finset
variable {m r : ℕ}

abbrev choices (m r : ℕ) := ↥(powersetCard r (univ : Finset (Fin m)))
abbrev SignedSelection (m r : ℕ) := Σ S : choices m r, (↥S.val → Bool)

theorem choices_size (S : choices m r) : S.val.card = r :=
  (mem_powersetCard.mp S.property).2

theorem selection_card (m r : ℕ) :
    Fintype.card (SignedSelection m r) = m.choose r * 2^r := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, choices_size,
    sum_const, card_univ, smul_eq_mul, choices, card_powersetCard, Fintype.card_fin]

def signIndex (i : Fin m) (b : Bool) : Idx m := if b then Sum.inl i else Sum.inr i
def origin : Idx m → Fin m := Sum.elim id id

@[simp] theorem origin_index (i : Fin m) (b : Bool) : origin (signIndex i b) = i := by
  cases b <;> rfl

theorem signIndex_inj (i : Fin m) : Function.Injective (signIndex i) := by
  intro a b
  cases a <;> cases b <;> simp [signIndex]

def selected (A : SignedSelection m r) : Finset (Idx m) :=
  univ.image (fun i : A.1.val => signIndex i.val (A.2 i))

theorem sign_index_mem (A : SignedSelection m r) (i : A.1.val) :
    signIndex i.val (A.2 i) ∈ selected A :=
  mem_image.mpr ⟨i, mem_univ _,rfl⟩

theorem selected_card (A : SignedSelection m r) : (selected A).card = r := by
  unfold selected
  rw [card_image_of_injective,card_univ,Fintype.card_coe,choices_size]
  intro i j h
  exact Subtype.ext (by simpa using congrArg origin h)

theorem selected_origin (A : SignedSelection m r) : (selected A).image origin = A.1.val := by
  ext i
  simp [selected,image_image, Function.comp_def]

theorem selected_unique (A : SignedSelection m r) {i j : Idx m}
    (b : i ∈ selected A) (c : j ∈ selected A) (e : origin i = origin j) : i = j := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp b
  obtain ⟨y,_,rfl⟩ := mem_image.mp c
  have v : x=y := Subtype.ext (by simpa using e)
  rw [v]

theorem selected_iso (A : SignedSelection m r) : admissible (selected A) := by
  intro i b c
  exact Sum.inl_ne_inr (selected_unique A b c rfl)

theorem selected_injective : Function.Injective (selected (m:=m) (r:=r)) := by
  rintro ⟨S,a⟩ ⟨T,b⟩ h
  have e : S=T := Subtype.ext (by
    have g := congrArg (fun V => Finset.image origin V) h
    simpa only [selected_origin] using g)
  subst T
  congr 1
  funext i
  apply signIndex_inj
  have x : signIndex i.val (a i) ∈ selected (m:=m) (r:=r) ⟨S,a⟩ := sign_index_mem ⟨S,a⟩ i
  rw [h] at x
  exact selected_unique ⟨S,b⟩ x (sign_index_mem ⟨S,b⟩ i) (by simp)

end SP03.Series
end
