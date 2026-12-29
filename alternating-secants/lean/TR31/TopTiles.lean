module

public import TR31.TopColor
public import Mathlib.Data.ZMod.Defs

/-!
# Transverse tiles with p sites

A tile in direction t contains a center and its p-1 neighbors obtained
by changing a single coordinate other than t. We use the weighted sum
in ℤ/pℤ to label these p sites. The construction works for composite p.
-/

@[expose] public section
namespace TR31.Split
open Function Fintype Lines

/-- A cover by tiles of parallel lines, with at most w tiles per direction.
A tile uses one position per transverse coordinate and one alternative
position for each. Slot t is the center, slot i ≠ t changes position i. -/
def HasTiles (p k w : ℕ) : Prop :=
  ∃ base moved : Fin p → Fin w → Grid p k,
    ∀ x : Grid p k, ∃ (t : Fin p) (j : Fin w) (l : Fin p),
      ∀ i, i ≠ t → moved t j i ≠ base t j i ∧
        x i = if i = l then moved t j i else base t j i

namespace Tiles
variable {p L k w : ℕ} [NeZero p]

def slot (t : Fin p) (x : Grid p p) : Fin p := t + ∑ i, (i-t) * x i

private theorem slot_update (t : Fin p) (x : Grid p p) (a : Fin p) :
    slot t (update x t a) = slot t x := by
  unfold slot
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = t <;> simp [h]

private theorem slot_add (t : Fin p) (x : Grid p p) (j : Fin p) :
    slot t (x + Pi.single j 1) = slot t x + (j-t) := by
  simp [slot, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, add_assoc]

/-- One representative of each tile after setting its free coordinate to zero. -/
def center (t : Fin p) (x : Grid p p) : Grid p p :=
  update (x - Pi.single (slot t x) 1) t 0

abbrev Centers (t : Fin p) := {y : Grid p p // slot t y = t ∧ y t = 0}

theorem center_mem (t : Fin p) (x : Grid p p) :
    slot t (center t x) = t ∧ center t x t = 0 := by
  have h := slot_add t (x - Pi.single (slot t x) 1) (slot t x)
  rw [sub_add_cancel] at h
  refine ⟨?_, update_self ..⟩
  rw [center, slot_update]
  apply add_right_cancel (b := slot t x - t)
  rw [← h, add_comm t, sub_add_cancel]

private def expand (t : Fin p) (x : Centers t × Fin p × Fin p) : Grid p p :=
  update (x.1.val + Pi.single x.2.1 1) t x.2.2

private theorem expand_slot (t : Fin p) (x : Centers t × Fin p × Fin p) :
    slot t (expand t x) = x.2.1 := by
  rw [expand, slot_update, slot_add, x.1.property.1, add_comm t, sub_add_cancel]

private theorem expand_center (t : Fin p) (x : Centers t × Fin p × Fin p) :
    center t (expand t x) = x.1.val := by
  rw [center, expand_slot, expand]
  funext i
  by_cases h : i = t
  · simp [h, x.1.property.2]
  · simp [h]

theorem center_bound (t : Fin p) : card (Centers t) * (p*p) ≤ p^p := by
  have hinj : Injective (expand t) := by
    intro x y hxy
    apply Prod.ext
    · apply Subtype.ext
      rw [← expand_center t x, ← expand_center t y, hxy]
    · apply Prod.ext
      · rw [← expand_slot t x, ← expand_slot t y, hxy]
      · simpa [expand] using congrFun hxy t
  simpa using card_le_of_injective _ hinj

variable [NeZero L]

abbrev Tags (c : Grid p L → Fin p) (t : Fin p) := ↥(roots c t) × Centers t

private theorem tag_bound {c : Grid p L → Fin p} (h : Balanced c)
    (hk : k = L*p) (hw : k^p ≤ p * (p*k) * w) (t : Fin p) :
    card (Tags c t) ≤ w := by
  have hL := NeZero.pos L
  have hp := NeZero.pos p
  have hk' : 0 < k := hk.symm ▸ Nat.mul_pos hL hp
  have hc := h.count t
  rw [fiber_card h.constant] at hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp (Nat.mul_pos hp hk'))
  refine le_trans ?_ hw
  rw [hk, mul_pow, card_prod]
  calc
    _ = (p * ((roots c t).card * L)) * (card (Centers t) * (p*p)) := by
      rw [Fintype.card_coe]
      ring
    _ ≤ L^p * p^p := Nat.mul_le_mul hc.le (center_bound t)

theorem balanced_tiles {c : Grid p L → Fin p} (h : Balanced c)
    (hp : 1 < p) (hk : k = L*p) (hw : k^p ≤ p * (p*k) * w) : HasTiles p k w := by
  let e : Fin k ≃ Fin L × Fin p := equivOfCardEq (by simp [hk])
  let f (t : Fin p) : Tags c t ↪ Fin w :=
    (Embedding.nonempty_of_card_le (by rw [card_fin]; exact tag_bound h hk hw t)).some
  let zero : Fin w → Grid p k := fun _ _ ↦ e.symm (0,0)
  let b (t : Fin p) (a : Tags c t) : Grid p k := fun i ↦ e.symm (a.1.val i,a.2.val i)
  let d (t : Fin p) (a : Tags c t) : Grid p k := fun i ↦ e.symm (a.1.val i,a.2.val i + 1)
  refine ⟨fun t ↦ extend (f t) (b t) zero, fun t ↦ extend (f t) (d t) zero, ?_⟩
  intro x
  let y : Grid p L := fun i ↦ (e (x i)).1
  let z : Grid p p := fun i ↦ (e (x i)).2
  let t := c y
  let a : Tags c t :=
    (⟨update y t 0, root_mem.mpr ⟨h.constant y _, update_self ..⟩⟩,
     ⟨center t z, center_mem t z⟩)
  refine ⟨t, f t a, slot t z, ?_⟩
  intro i hi
  simp only [(f t).injective.extend_apply]
  constructor
  · intro he
    have h1 := congrArg Prod.snd (e.symm.injective he)
    change a.2.val i + 1 = a.2.val i at h1
    have h10 : (1 : Fin p) = 0 := add_left_cancel (h1.trans (add_zero _).symm)
    have hval := congrArg Fin.val h10
    simp [Nat.mod_eq_of_lt hp] at hval
  · apply e.injective
    by_cases hs : i = slot t z
    · simp only [ite_eq_left hs, d, Equiv.apply_symm_apply]
      change (y i, z i) = (update y t 0 i, center t z i + 1)
      simp [center, hs, show slot t z ≠ t from hs ▸ hi]
    · simp only [ite_eq_right hs, b, Equiv.apply_symm_apply]
      change (y i, z i) = (update y t 0 i, center t z i)
      simp [center, hi, hs]

end Tiles

/-- Cubes with p ≥ 4, k a multiple of p times p!, and enough slots admit
a cover by transverse tiles. -/
theorem hasTiles_of_dvd {p L k w : ℕ} (hp : 4 ≤ p) (hL : 0 < L)
    (hd : p.factorial ∣ L) (hk : k = L*p) (hw : k^p ≤ p * (p*k) * w) :
    HasTiles p k w := by
  let : NeZero p := ⟨by omega⟩
  let : NeZero L := ⟨by omega⟩
  obtain ⟨c, h⟩ := Lines.exists_balanced hp hL hd
  exact Tiles.balanced_tiles h (by omega) hk hw

end TR31.Split
