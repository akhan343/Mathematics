module
public import RA18.SplitCompatible
@[expose] public section
/-! A counting lemma for laminar families and the rank bound on directions. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)

def Nested {α : Type} (F : Finset (Finset α)) :=
  ∀ a ∈ F, ∀ b ∈ F, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

lemma count_nested {α : Type} (U : Finset α) (hu : U.Nonempty)
    (F : Finset (Finset α)) (hF : ∀ a ∈ F, a.Nonempty ∧ a ⊆ U)
    (h : Nested F) : F.card + 1 ≤ 2*U.card := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    let G := F.erase U
    have hG (a) (ha : a ∈ G) : a ⊂ U :=
      Finset.ssubset_iff_subset_ne.mpr ⟨(hF _ (mem_of_mem_erase ha)).2,(mem_erase.mp ha).1⟩
    have hle : F.card ≤ G.card+1 := by
      unfold G
      by_cases h : U ∈ F
      · rw [card_erase_of_mem h];omega
      rw [erase_eq_of_notMem h];omega
    by_cases hg : G.Nonempty
    · obtain ⟨P,hp,hmax⟩ := exists_max_image G card hg
      have hp' := hG P hp
      have hn := (hF _ (mem_of_mem_erase hp)).1
      have hc : (U \ P).Nonempty := by
        obtain ⟨i,hi,hi'⟩ := not_subset.mp hp'.2
        exact ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩
      have ht (K : Finset (Finset α)) (hk : K ⊆ G) : Nested K :=
        fun a ha b hb => h a (mem_of_mem_erase (hk ha)) b (mem_of_mem_erase (hk hb))
      let p := fun a => a ⊆ P
      have hl := ih P hp' hn (G.filter p)
        (fun a ha => ⟨(hF _ (mem_of_mem_erase (mem_filter.mp ha).1)).1,(mem_filter.mp ha).2⟩)
        (ht _ (filter_subset _ _))
      have hd (a) (ha : a ∈ G.filter (fun a => ¬ p a)) : a.Nonempty ∧ a ⊆ U \ P := by
        obtain ⟨ha,he⟩ := mem_filter.mp ha
        refine ⟨(hF _ (mem_of_mem_erase ha)).1,?_⟩
        rcases ht G (Subset.rfl) a ha P hp with hh|hh|hh
        · exact False.elim (he hh)
        · have hi : P ⊂ a := ssubset_def.mpr ⟨hh,he⟩
          exact False.elim ((hmax a ha).not_gt (card_lt_card hi))
        exact fun i hi => mem_sdiff.mpr ⟨(hG a ha).1 hi,disjoint_left.mp hh hi⟩
      have hr := ih _ (sdiff_ssubset hp'.1 hn) hc _ hd (ht _ (filter_subset _ _))
      rw [card_sdiff_of_subset hp'.1] at hr
      have hh := card_filter_add_card_filter_not (s:=G) p
      have hm := card_lt_card hp'
      omega
    have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hg)
    have hh := card_pos.mpr hu
    omega

def part {α : Type} [Fintype α] (root : α) (f : α → ℝ) :=
  univ.filter (fun i => f i ≠ f root)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}

omit [Fintype ι] in
lemma laminar (D : Base A S B C b) (h : Compatible A B) (root : ↥S) (L : Finset ι) :
    Nested (L.image (fun i => part root (coord B (A i)))) := by
  intro a ha d hd
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  obtain ⟨q,_,rfl⟩ := mem_image.mp hd
  by_contra! hn
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hn.1
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hn.2.1
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hn.2.2
  simp only [part,mem_filter,mem_univ,true_and,ne_eq,not_not] at hi hi' hj hj' hk hk'
  have h1 := (D.simple.two (D.ins p) i root j hi).resolve_right hj
  have h2 := (D.simple.two (D.ins q) i root k hi').resolve_right hk
  exact h p q i j k root ⟨h1.symm,hk',by rw [hk'];exact hi⟩
    ⟨h2.symm,hj',by rw [hj'];exact hi'⟩

lemma two_value {α : Type} [Fintype α] {M : Frame α r} (H : Simple M) (root : α)
    {x y : Fin r → ℝ} (hx : Inserts M x) (hy : Inserts M y)
    (he : part root (coord M x) = part root (coord M y)) : ∃ a : ℝ, x = a • y := by
  let f := coord M x
  let g := coord M y
  obtain ⟨j,hj⟩ := H.nonconstant hx root
  have hs (i : α) : f i = f root ↔ g i = g root := by
    have ha := congrArg (fun K => i ∈ K) he
    apply not_iff_not.mp
    simpa [part,f,g] using ha
  have ht : g root ≠ g j := fun h => hj ((hs j).mpr h.symm).symm
  let a := (f j - f root)/(g j - g root)
  let d := f root - a*g root
  have hf : f = a • g + d • (fun _ => 1 : α → ℝ) := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,d]
    by_cases hh : f i = f root
    · rw [hh,(hs i).mp hh]; ring
    have h1 : f i = f j := (H.two hx root j i hj).resolve_left hh
    have h2 : g i = g j := (H.two hy root j i ht).resolve_left (mt (hs i).mpr hh)
    have h3 : a*(g j - g root) = f j - f root := div_mul_cancel₀ _ (sub_ne_zero.mpr ht.symm)
    rw [h1,h2];linarith
  have hr : Mᵀ *ᵥ f = x := H.restore x
  rw [hf,mulVec_add,mulVec_smul,mulVec_smul,H.balance,smul_zero,add_zero,
    show Mᵀ *ᵥ g = y from H.restore y] at hr
  exact ⟨a,hr.symm⟩

def Lines (A : Frame ι r) (L : Finset ι) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, ∀ t : ℝ, A i = t • A j → i = j

omit [Fintype ι] in
theorem Base.card (D : Base A S B C b) (h : Compatible A B)
    (L : Finset ι) (hl : Lines A L) : L.card+1 ≤ 2*r := by
  obtain ⟨root⟩ : Nonempty ↥S := Fintype.card_pos_iff.mp (by rw [D.simple.size];omega)
  let U := univ.erase root
  let f := fun i => part root (coord B (A i))
  have h0 (i : ι) : (f i).Nonempty ∧ f i ⊆ U := by
    obtain ⟨j,hj⟩ := D.simple.nonconstant (D.ins i) root
    refine ⟨⟨j,mem_filter.mpr ⟨mem_univ _,Ne.symm hj⟩⟩,fun k hk => ?_⟩
    exact mem_erase.mpr ⟨ne_of_apply_ne _ (mem_filter.mp hk).2,mem_univ _⟩
  have hc := count_nested U ((h0 root.val).1.mono (h0 root.val).2) (L.image f)
    (by intro T hT;obtain ⟨i,_,rfl⟩ := mem_image.mp hT; exact h0 i)
    (laminar D h root L)
  have hi : Set.InjOn f L := by
    intro i hi j hj he
    obtain ⟨a,ha⟩ := two_value D.simple root (D.ins i) (D.ins j) he
    exact hl i hi j hj a ha
  unfold U at hc
  rwa [card_image_of_injOn hi,card_erase_of_mem (mem_univ _),card_univ,D.simple.size,
    Nat.add_sub_cancel] at hc

end RA18.Cuts
