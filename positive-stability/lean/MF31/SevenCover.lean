module

public import MF31.SevenSwitch

/-! # A vertex cover with a distinguished column -/
@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

def Friendly (A : M) : Prop :=
  ∃ (J : Finset V) (j k : V), J.card = 5 ∧ j ∉ J ∧ (∀ i ∈ J, ∀ l ∈ J, 0 < A i l) ∧
    (∀ i ∈ J, 0 ≤ A i j) ∧ (∀ i ∈ J, i ≠ k → 0 < A i j)

private theorem pick (A : M) (ha : ∀ i, 0 < A i i)
    (hthree : ∀ i j k l p q, [i,j,k,l,p,q].Nodup →
      bad A i j → bad A k l → bad A p q → False)
    (hfour : ∀ a b c d e f g h, ([{a,b},{c,d},{e,f},{g,h}] : List (Finset V)).Nodup →
      bad A a b → bad A c d → bad A e f → bad A g h → False) :
    ∃ v : V, ∀ a b c d, a ≠ v → b ≠ v → c ≠ v → d ≠ v →
      bad A a b → bad A c d → ({a,b} : Finset V) = {c,d} := by
  have sep {i j : V} (h : bad A i j) : i ≠ j := by
    rintro rfl
    exact (mul_pos (ha i) (ha i)).not_ge h
  by_cases star : ∃ v i j, bad A v i ∧ bad A v j ∧ i ≠ j
  · obtain ⟨v,i,j,hi,hj,hij⟩ := star
    refine ⟨v,fun a b c d hav hbv hcv hdv hab hcd => ?_⟩
    by_contra ne
    have hv (x y w : V) (hx : x ≠ v) (hy : y ≠ v) : ({v,w} : Finset V) ≠ {x,y} := by
      intro e
      have h : v ∈ ({x,y} : Finset V) := e ▸ mem_insert_self _ _
      simp at h
      grind
    have hv' : ({v,i} : Finset V) ≠ {v,j} := by
      intro e
      have h : i ∈ ({v,j} : Finset V) := by rw [←e]; simp
      simp at h
      exact hij (h.resolve_left (sep hi).symm)
    exact hfour _ _ _ _ _ _ _ _ (by
      simp [hv',ne,hv a b i hav hbv,hv c d i hcv hdv,hv a b j hav hbv,hv c d j hcv hdv])
      hi hj hab hcd
  push Not at star
  by_cases some : ∃ v w, bad A v w
  · obtain ⟨v,w,hvw⟩ := some
    refine ⟨v,fun a b c d hav hbv hcv hdv hab hcd => ?_⟩
    by_contra ne
    have uniq (x y z : V) (h₁ : bad A x y) (h₂ : bad A x z) : y = z := star _ _ _ h₁ h₂
    have dis (x y u t : V) (h : bad A x y) (h' : bad A u t)
        (hn : ({x,y} : Finset V) ≠ {u,t}) :
        x ≠ u ∧ x ≠ t ∧ y ≠ u ∧ y ≠ t := by
      have h1 := (bad_comm A x y).mp h
      have h2 := (bad_comm A u t).mp h'
      have he (j k : V) : ({j,k} : Finset V) = {k,j} := by ext; simp [or_comm]
      refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl
      · exact hn (by rw [uniq _ _ _ h h'])
      · exact hn (by rw [uniq _ _ _ h h2,he])
      · exact hn (by rw [uniq _ _ _ h1 h',he])
      · exact hn (by rw [uniq _ _ _ h1 h2])
    have hv (x y : V) (hx : x ≠ v) (hy : y ≠ v) : ({v,w} : Finset V) ≠ {x,y} := by
      intro e
      have h : v ∈ ({x,y} : Finset V) := by rw [← e]; simp
      simp at h
      grind
    apply hthree _ _ _ _ _ _ _ hvw hab hcd
    have := dis _ _ _ _ hab hcd ne
    have := dis _ _ _ _ hvw hab (hv a b hav hbv)
    have := dis _ _ _ _ hvw hcd (hv c d hcv hdv)
    simp [sep hvw,sep hab,sep hcd]
    grind
  push Not at some
  exact ⟨0,fun a b _ _ _ _ _ _ hab _ => (some a b hab).elim⟩


theorem cover (A : M) (ha : ∀ i, 0 < A i i) (hgood : ∀ i j, ¬ bad A i j → 0 < A i j)
    (hthree : ∀ i j k l p q, [i,j,k,l,p,q].Nodup →
      bad A i j → bad A k l → bad A p q → False)
    (hfour : ∀ a b c d e f g h, ([{a,b},{c,d},{e,f},{g,h}] : List (Finset V)).Nodup →
      bad A a b → bad A c d → bad A e f → bad A g h → False) :
    Friendly A ∨ Friendly Aᵀ := by
  obtain ⟨v,hv⟩ := pick A ha hthree hfour
  obtain ⟨j,k,hj,h⟩ : ∃ j k, j ≠ v ∧ ∀ a b, a ≠ v → b ≠ v →
      bad A a b → ({a,b} : Finset V) = {j,k} := by
    by_cases hh : ∃ a b, a ≠ v ∧ b ≠ v ∧ bad A a b
    · obtain ⟨j,k,hj,hk,he⟩ := hh
      exact ⟨j,k,hj,fun a b h₁ h₂ h₃ => hv _ _ _ _ h₁ h₂ hj hk h₃ he⟩
    push Not at hh
    obtain ⟨j,hj⟩ := exists_ne v
    exact ⟨j,j,hj,fun a b h₁ h₂ h₃ => (hh a b h₁ h₂ h₃).elim⟩
  let J := ({j,v} : Finset V)ᶜ
  have hc : J.card = 5 := by rw [show J = _ from rfl, card_compl,card_pair hj,Fintype.card_fin]
  have hj' : j ∉ J := by simp [J]
  have inJ {i : V} (hi : i ∈ J) : i ≠ j ∧ i ≠ v := by simpa [J] using hi
  have hp (i) (hi : i ∈ J) (l) (hl : l ∈ J) : 0 < A i l := by
    apply hgood
    intro hbad
    have e := h i l (inJ hi).2 (inJ hl).2 hbad
    have hmem : j ∈ ({i,l} : Finset V) := by rw [e]; simp
    simp at hmem
    exact hmem.elim (inJ hi).1.symm (inJ hl).1.symm
  have hn (i) (hi : i ∈ J) (hne : i ≠ k) : ¬ bad A i j := by
    intro hb
    have e := h i j (inJ hi).2 hj hb
    have hmem : i ∈ ({j,k} : Finset V) := by rw [← e]; simp
    simp at hmem
    exact hmem.elim (inJ hi).1 hne
  have hor : 0 ≤ A k j ∨ 0 ≤ A j k := by
    by_contra! he
    exact (hgood k j (mul_pos_of_neg_of_neg he.1 he.2).not_ge).not_ge he.1.le
  rcases hor with hk|hk
  · left
    refine ⟨J,j,k,hc,hj',hp,?_,fun i hi he => hgood _ _ (hn i hi he)⟩
    intro i hi
    by_cases hil : i = k
    · exact hil.symm ▸ hk
    exact (hgood _ _ (hn i hi hil)).le
  · right
    have hq (i) (hi : i ∈ J) (he : i ≠ k) := hgood j i ((bad_comm A i j).not.mp (hn i hi he))
    refine ⟨J,j,k,hc,hj',fun i hi l hl => hp l hl i hi,?_,hq⟩
    intro i hi
    by_cases hil : i = k
    · subst i; exact hk
    exact (hq i hi hil).le

end
end MF31.SevenGraph
#print axioms MF31.SevenGraph.cover

