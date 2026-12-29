module
public import TR31.TopMatrix

/-!
# A balanced partition from three pairs of coordinate tests

The hypotheses are p ≥ 4 and p dividing L². Choose L²/p ordered
low/high pairs. Each of the first three directions is determined by
testing the next two coordinates cyclically. The three events are disjoint.
Assign the unused triples equally to the remaining directions.
-/

@[expose] public section
namespace TR31.Split.Lines.Pairs
open Fintype Function

variable {r L b : ℕ}

structure System (L : ℕ) where
  low : Finset (Fin L)
  pairs : Finset (Fin L × Fin L)
  subset : pairs ⊆ low ×ˢ lowᶜ

lemma select_pairs (hr : 1 ≤ r) (hb : L^2 = (3+r)*b) :
    ∃ P : System L, P.pairs.card = b := by
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ (α := Fin L)) (show L/2 ≤ _ by simp; omega)
  have h : b ≤ (s ×ˢ sᶜ).card := by
    rw [Finset.card_product, Finset.card_compl, hs, card_fin]
    have h₄ : 4*b ≤ L^2 := hb.symm ▸ Nat.mul_le_mul_right b (by omega : 4 ≤ 3+r)
    have h' : L^2 ≤ 4*(L/2*(L-L/2))+1 := by
      rcases show L = 2*(L/2) ∨ L = 2*(L/2)+1 by omega with h|h
      · rw [show L-L/2=L/2 by omega]
        nlinarith
      · rw [show L-L/2=L/2+1 by omega]
        nlinarith
    omega
  obtain ⟨R,hR,hc⟩ := Finset.exists_subset_card_eq h
  exact ⟨⟨s,R,hR⟩,hc⟩

variable (P : System L)

def choice (x : Grid 3 L) : Fin 4 :=
  if (x 1,x 2) ∈ P.pairs then 0
  else if (x 2,x 0) ∈ P.pairs then 1
  else if (x 0,x 1) ∈ P.pairs then 2
  else 3

lemma disjoint {x y z : Fin L} (h : (x,y) ∈ P.pairs) (h' : (y,z) ∈ P.pairs) :
    False :=
  (Finset.mem_compl.mp (Finset.mem_product.mp (P.subset h)).2)
    (Finset.mem_product.mp (P.subset h')).1

def rotate (i : Fin 3) : Grid 3 L ≃ (Fin L × Fin L) × Fin L :=
  { toFun := fun x => ((x (i+1),x (i+2)),x i)
    invFun := fun y => if i = 0 then ![y.2,y.1.1,y.1.2]
      else if i = 1 then ![y.1.2,y.2,y.1.1] else ![y.1.1,y.1.2,y.2]
    left_inv := by
      intro x
      funext j
      fin_cases i <;> fin_cases j <;> rfl
    right_inv := by intro y; fin_cases i <;> rfl }

lemma choice_iff (x : Grid 3 L) (i : Fin 3) :
    choice P x = i.castSucc ↔ (rotate i x).1 ∈ P.pairs := by
  have h₀ := disjoint P (x:=x 1) (y:=x 2) (z:=x 0)
  have h₁ := disjoint P (x:=x 2) (y:=x 0) (z:=x 1)
  have h₂ := disjoint P (x:=x 0) (y:=x 1) (z:=x 2)
  fin_cases i
  · change choice P x = 0 ↔ (x 1,x 2) ∈ P.pairs
    unfold choice
    split_ifs <;> tauto
  · change choice P x = 1 ↔ (x 2,x 0) ∈ P.pairs
    unfold choice
    split_ifs <;> tauto
  · change choice P x = 2 ↔ (x 0,x 1) ∈ P.pairs
    unfold choice
    split_ifs <;> tauto

lemma fiber {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (u : X ≃ Y × Z) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q (u x).1) :
    card {x // p x} = card {y // q y} * card Z := by
  let e : {x // p x} ≃ {y // q y} × Z :=
    { toFun := fun x => (⟨(u x.val).1,(h x.val).mp x.property⟩,(u x.val).2)
      invFun := fun y => ⟨u.symm (y.1.val,y.2), (h _).mpr (by
        rw [u.apply_symm_apply]; exact y.1.property)⟩
      left_inv := fun x => Subtype.ext (u.symm_apply_apply _)
      right_inv := by
        intro y
        apply Prod.ext
        · exact Subtype.ext (congrArg Prod.fst (u.apply_symm_apply (y.1.val,y.2)))
        · exact congrArg (@Prod.snd Y Z) (u.apply_symm_apply (y.1.val,y.2)) }
  rw [card_congr e,card_prod]

lemma count_first (i : Fin 3) :
    card {x // choice P x = i.castSucc} = P.pairs.card * L := by
  rw [fiber (rotate i) _ (fun u => u ∈ P.pairs) (fun x => choice_iff P x i),
    card_fin, Fintype.card_coe]

abbrev Rest (P : System L) := {x // choice P x = 3}

lemma count_rest (h : P.pairs.card = b) (hb : L^2 = (3+r)*b) :
    card (Rest P) = r*(b*L) := by
  have hs : (∑ i, card {x // choice P x = i}) = L^3 := by
    simpa using Fintype.sum_fiberwise (choice P) (fun _ => (1:ℕ))
  rw [Fin.sum_univ_four] at hs
  change card {x // choice P x = (0 : Fin 3).castSucc} +
    card {x // choice P x = (1 : Fin 3).castSucc} +
    card {x // choice P x = (2 : Fin 3).castSucc} + card (Rest P) = L^3 at hs
  rw [count_first,count_first,count_first,h,pow_succ,hb] at hs
  nlinarith

variable (E : Rest P ≃ Fin r × Fin (b*L))

def color (x : Grid 3 L) : Fin (3+r) :=
  if h : choice P x = 3 then Fin.natAdd 3 (E ⟨x,h⟩).1
  else Fin.castAdd r (⟨(choice P x).val,by omega⟩ : Fin 3)

lemma first_iff (i : Fin 3) (x : Grid 3 L) :
    color P E x = i.castAdd r ↔ choice P x = i.castSucc := by
  unfold color
  split <;> simp [Fin.ext_iff]
  omega

lemma last_iff (j : Fin r) (x : Grid 3 L) :
    color P E x = j.natAdd 3 ↔ ∃ h : choice P x = 3, (E ⟨x,h⟩).1 = j := by
  unfold color
  split <;> simp_all [Fin.ext_iff]
  omega

lemma counts (h : P.pairs.card = b) (i : Fin (3+r)) :
    card {x // color P E x = i} = b*L := by
  induction i using Fin.addCases with
  | left i =>
    rw [card_congr (Equiv.subtypeEquiv (Equiv.refl _)
      (q := fun x => choice P x = i.castSucc) (fun x => first_iff P E i x)),count_first,h]
  | right j =>
    let e : {x // color P E x = j.natAdd 3} ≃ Fin (b*L) :=
      { toFun := fun x => (E ⟨x.val, ((last_iff P E j x.val).mp x.property).choose⟩).2
        invFun := fun y => ⟨(E.symm (j,y)).val,(last_iff P E j _).mpr
          ⟨(E.symm (j,y)).property,by simp⟩⟩
        left_inv := by
          intro x
          apply Subtype.ext
          obtain ⟨hx,hx'⟩ := (last_iff P E j x.val).mp x.property
          change (E.symm (j,(E ⟨x.val,hx⟩).2)).val = x.val
          have he : (j,(E ⟨x.val,hx⟩).2) = E ⟨x.val,hx⟩ := Prod.ext hx'.symm rfl
          rw [he,E.symm_apply_apply]
        right_inv := by
          intro y
          change (E (E.symm (j,y))).2 = y
          simp }
    rw [card_congr e,card_fin]

def front (x : Grid (3+r) L) : Grid 3 L := fun i => x (i.castAdd r)

lemma fixed (x : Grid (3+r) L) (a : Fin L) :
    color P E (front (update x (color P E (front x)) a)) = color P E (front x) := by
  generalize ht : color P E (front x) = t
  induction t using Fin.addCases with
  | left i =>
    rw [first_iff,choice_iff]
    have hv := (choice_iff P _ i).mp ((first_iff P E _ _).mp ht)
    have h1 : (i+1).castAdd r ≠ i.castAdd r := by
      intro h; have := Fin.castAdd_injective _ _ h; revert this; fin_cases i <;> decide
    have h2 : (i+2).castAdd r ≠ i.castAdd r := by
      intro h; have := Fin.castAdd_injective _ _ h; revert this; fin_cases i <;> decide
    simpa [rotate,front,h1,h2] using hv
  | right j =>
    have h : front (update x (j.natAdd 3) a) = front x := by
      funext i
      exact update_of_ne (show i.castAdd r ≠ j.natAdd 3 by simp [Fin.ext_iff]; omega) _ _
    rwa [h]

end TR31.Split.Lines.Pairs

namespace TR31.Split.Lines
open Pairs Fintype

/-- Equal numbers of coordinate lines in all p directions. It suffices
that p divide the square of the alphabet size. -/
theorem balanced_of_dvd_square {p L : ℕ} (hp : 4 ≤ p) (hd : p ∣ L^2) :
    ∃ c : Grid p L → Fin p, Balanced c := by
  obtain ⟨r,rfl⟩ : ∃ r, p = 3+r := ⟨p-3,by omega⟩
  obtain ⟨b,hb⟩ := hd
  obtain ⟨P,hP⟩ := select_pairs (by omega) hb
  let E : Rest P ≃ Fin r × Fin (b*L) := equivOfCardEq (by
    rw [count_rest P hP hb,card_prod,card_fin,card_fin])
  refine ⟨fun x => color P E (front x),fixed P E,?_⟩
  intro i
  let u := (Fin.appendEquiv (α := Fin L) 3 r).symm
  have h : card {x : Grid (3+r) L // color P E (front x) = i} =
      card {x // color P E x = i} * card (Grid r L) :=
    fiber u _ _ (fun _ => Iff.rfl)
  rw [h,counts P E hP,card_fun,card_fin,card_fin,pow_add,pow_succ,hb]
  ring

end TR31.Split.Lines

namespace TR31.Split

/-- A tiling certificate at width k = Lp under p dividing L². -/
theorem hasTiles_of_dvd_square {p L k w : ℕ} (hp : 4 ≤ p) (hL : 0 < L)
    (hd : p ∣ L^2) (hk : k = L*p) (hw : k^p ≤ p * (p*k) * w) :
    HasTiles p k w := by
  let : NeZero p := ⟨by omega⟩
  let : NeZero L := ⟨by omega⟩
  obtain ⟨c,h⟩ := Lines.balanced_of_dvd_square hp hd
  exact Tiles.balanced_tiles h (by omega) hk hw

/-- The full top determinant has a unit specialization with the prescribed
equal number of frames per tag. Additional coordinates are unrestricted. -/
theorem unit_witness_of_dvd_square {p L k : ℕ} {a : ℕ → ℕ}
    (hp : 4 ≤ p) (hL : 0 < L) (hd : p ∣ L^2) (hk : k = L*p)
    (m : ℕ) (ha : ∀ t : Fin p, k^(p-1)/p^2 ≤ a (t.val+1)) :
    ∃ (r : Fin (k^p) → Row p) (c : Fin (k^p) → Col p),
      (∀ i, RowOK (cuts k) p (m+p*k) (r i)) ∧
      (∀ j, ColOK (cuts k) p (m+p*k) a (c j)) ∧
      ∃ x : Frame p ℤ, IsUnit (mat (cuts k) x r c).det := by
  have hdiv : p^2 ∣ k^(p-1) := (pow_dvd_pow_of_dvd (show p ∣ k by rw [hk]; simp) 2).trans
    (pow_dvd_pow _ (by omega))
  have he : p^2*(k^(p-1)/p^2) = k^(p-1) := Nat.mul_div_cancel' hdiv
  apply HasTiles.unit_witness (hasTiles_of_dvd_square hp hL hd hk ?_) m ha
  rw [show p*(p*k)*(k^(p-1)/p^2) = p^2*(k^(p-1)/p^2)*k by ring,
    he,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]

#print axioms Lines.balanced_of_dvd_square
#print axioms hasTiles_of_dvd_square
#print axioms unit_witness_of_dvd_square
end TR31.Split
