module
public import SP03.SymAffineNextFullMath

/-! A contributing pair of columns has one of six factorizations of a
quartic word, possibly with homogenizing letters evaluated at one. The
two tables prove a bijection of contributing pairs and occupied slots.
The projection kills all unassigned pairs. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Full
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber SymHidden
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem place_perm (i : Var) (l : List Var) : (i::l).Perm (place i l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons j l ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    exact (List.Perm.swap _ _ _).trans (ih.cons _)

theorem order_perm (l : List Var) : l.Perm (order l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons i l ih => exact (ih.cons i).trans (place_perm _ _)

theorem ordered (l : List Var) : word l = word (order l) :=
  ((order_perm l).map _).prod_eq

theorem append_key (l r : List Var) : Third.key (l++r) = Third.key l ^^^ Third.key r := by
  induction l with
  | nil => simp [Third.key]
  | cons i l ih => simp [Third.key,ih,Nat.xor_assoc]

private theorem route {A B : Type} [Fintype A] [Fintype B]
    (X : A → Alg) (Y : B → Alg) (f : A → B) (g : B → A)
    (keep : A → Bool) (s : B → ℕ)
    (good : ∀ a, keep a = true → g (f a) = a ∧ s (f a) < grid ∧ Y (f a) = X a)
    (low : ∀ a, keep a ≠ true → X a = 0)
    (back : ∀ b, s b < grid → f (g b) = b ∧ keep (g b) = true)
    (row : ∑ a, X a = 0) :
    (∑ b, if s b < grid then Y b else 0) = 0 := by
  have d : (∑ a with keep a, X a) = 0 := by
    rw [Finset.sum_filter]
    refine Eq.trans ?_ row
    apply Finset.sum_congr rfl
    intro a _
    split
    · rfl
    exact (low a (by assumption)).symm
  rw [← Finset.sum_filter,← d]
  refine Finset.sum_bij' (fun b _ => g b) (fun a _ => f a)
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(back b (Finset.mem_filter.mp hb).2).2⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(good a (Finset.mem_filter.mp ha).2).2.1⟩
  · intro b hb
    exact (back b (Finset.mem_filter.mp hb).2).1
  · intro a ha
    exact (good a (Finset.mem_filter.mp ha).2).1
  intro b hb
  obtain ⟨t,h⟩ := back b (Finset.mem_filter.mp hb).2
  have r := (good (g b) h).2.2
  rwa [t] at r

abbrev Pairs := Fin w × Fin w
abbrev Slots := Fin N × Fin 6
def pairIndex (x : Pairs) := x.1.val * w + x.2.val
def slotIndex (x : Slots) := x.1.val * 6 + x.2.val
def toPair (s : ℕ) : Pairs := (⟨s/w%w, by unfold w;omega⟩,⟨s%w, by unfold w;omega⟩)
def toSlot (s : ℕ) : Slots := (⟨s/6%N,by unfold N p h; omega⟩,⟨s%6,by omega⟩)

theorem pair_eq (x : Pairs) : toPair (pairIndex x) = x := by
  apply Prod.ext <;> apply Fin.ext <;> simp [toPair,pairIndex,w]; omega

theorem slot_eq (x : Slots) : toSlot (slotIndex x) = x := by
  apply Prod.ext <;> apply Fin.ext <;> simp [toSlot,slotIndex,N,p,h]; omega

theorem pair_back (s : ℕ) (b : s < grid) : pairIndex (toPair s) = s := by
  simp [pairIndex,toPair,w]
  unfold grid w at b
  omega

theorem div_w (a : Pairs) : pairIndex a / w = a.1.val := by
  unfold pairIndex w
  omega

theorem mod_w (a : Pairs) : pairIndex a % w = a.2.val := by
  unfold pairIndex w
  omega

variable {pivs pairs tags fwd rev : Keys}
    (shape : between 0 w (signed pairs tags))
    (dir : between 0 grid (direct pivs pairs tags fwd rev))
    (back : between 0 slots (backward tags fwd rev))

include shape in
theorem omitted (a : Pairs) (ha : joint tags (pairIndex a) ≠ true) :
    image (word (raw pairs a.1.val a.2.val)) = 0 := by
  have eq (m : Fin w) : tags m.val = Third.key (decode 2 (pairs m.val)) :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (shape m.val (Nat.zero_le _) m.isLt)).1
  have t : jointWord (raw pairs a.1.val a.2.val) ≠ true := by
    rw [← Third.key_joint,raw,append_key,← eq,← eq]
    rwa [joint,div_w,mod_w] at ha
  rw [image,LinearMap.comp_apply,AlgHom.toLinearMap_apply,word_read,kill _ t]

include shape dir back in
theorem collect (c : ℕ → ℕ → k)
    (rows : (∑ m : Fin w, ∑ t : Fin w,
      c m.val t.val • image (word (raw pairs m.val t.val))) = 0) :
    (∑ i : Fin N, (∑ d : Fin 6,
      let s := split rev i.val d.val
      if s < grid then c (s/w) (s%w) else 0) • image (word (decode 4 (pivs i.val)))) = 0 := by
  let f (a : Pairs) := fwd (pairIndex a)
  let g (b : Slots) := split rev b.1.val b.2.val
  let X (a : Pairs) := c a.1.val a.2.val • image (word (raw pairs a.1.val a.2.val))
  let Y (b : Slots) := c (g b / w) (g b % w) • image (word (decode 4 (pivs b.1.val)))
  have z : (∑ a : Pairs, X a) = 0 := by rw [Fintype.sum_prod_type]; exact rows
  have u : (∑ b : Slots, if g b < grid then Y b else 0) = 0 := by
    refine route X Y (toSlot ∘ f) (toPair ∘ g) (joint tags ∘ pairIndex) g ?_ ?_ ?_ z
    · intro a ha
      change joint tags (pairIndex a) = true at ha
      have lim : pairIndex a < grid := by unfold grid pairIndex w; omega
      have t := dir (pairIndex a) (Nat.zero_le _) lim
      simp only [direct,ha,ite_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,div_w,mod_w] at t
      have b : f a < slots := t.1.1
      have v : (toSlot (f a)).1.val = f a / 6 :=
        Nat.mod_eq_of_lt (by unfold slots at b; omega)
      have e : g (toSlot (f a)) = pairIndex a := by
        change split rev (toSlot (f a)).1.val (f a%6) = pairIndex a
        rw [v]
        exact t.1.2
      simp only [Function.comp_apply,e,pair_eq,lim,true_and]
      unfold X Y
      rw [e,v,div_w,mod_w,ordered (raw _ _ _),t.2]
    · intro a ha
      unfold X
      rw [omitted shape a ha,smul_zero]
    · intro b hb
      have hi : slotIndex b < slots := by unfold slots slotIndex; omega
      have t := back (slotIndex b) (Nat.zero_le _) hi
      have hbᵣ : split rev b.1.val b.2.val < grid := hb
      simp only [backward,show slotIndex b / 6 = b.1.val by unfold slotIndex;omega,
        show slotIndex b % 6 = b.2.val by unfold slotIndex;omega,ite_eq_left hbᵣ,beq_iff_eq,
        Bool.and_eq_true] at t
      change joint tags (g b) = true ∧ fwd (g b) = slotIndex b at t
      simp only [Function.comp_apply,f,pair_back _ hb,t.1,t.2,slot_eq,and_self]
  rw [Fintype.sum_prod_type] at u
  simpa only [Finset.sum_smul,ite_smul,zero_smul,Y,g] using u

#print axioms collect
end SP03.SymAffine.Next.Full
end
