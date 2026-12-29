module

public import TR31.TopTiles
public import TR31.General

/-!
# Realizing transverse tiles by integral minors

Use a frame with one basis column for each of the p-1 transverse blocks.
Its remaining column is the sum of the shifted basis vectors. Replacing that
column yields the center of the tile. Replacing a transverse column instead
makes its shifted basis vector the only term visible in the remaining block.
Consequently the principal entries are signed units and all other entries vanish.
-/

@[expose] public section
namespace TR31.Split
open Matrix Lines

namespace TileMatrix

variable {p k w : ℕ}

def pos (i : Fin p) (v : Fin k) := i.val * k + v.val

private theorem pos_lt (i : Fin p) (v : Fin k) : pos i v < (i.val+1) * k := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left v.isLt _

private theorem pos_mono {i j : Fin p} (h : i < j) (u v : Fin k) : pos i u < pos j v :=
  (pos_lt i u).trans_le ((Nat.mul_le_mul_right k h).trans (Nat.le_add_right _ _))

private theorem pos_block (i t : Fin p) (u : Fin k) :
    InBlock (cuts k) (t.val+1) (pos i u) ↔ i = t := by
  simp only [InBlock, cuts, Nat.add_sub_cancel]
  constructor
  · rintro ⟨ha, hb⟩
    rcases lt_trichotomy i t with h | h | h
    · exact ((pos_lt i u).not_ge ((Nat.mul_le_mul_right k h).trans ha)).elim
    · exact h
    · exact (hb.not_ge ((Nat.mul_le_mul_right k h).trans (Nat.le_add_right _ _))).elim
  · rintro rfl
    exact ⟨Nat.le_add_right _ _, pos_lt _ _⟩

private theorem pos_eq (i j : Fin p) (u v : Fin k) :
    pos i u = pos j v ↔ i = j ∧ u = v := by
  constructor
  · intro h
    have hi := (pos_block i j u).mp (by rw [h]; exact (pos_block _ _ _).mpr rfl)
    subst j
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel h)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def row (x : Grid p k) : Row p := fun i ↦ pos i (x i)

def col (t : Fin p) (j : Fin w) (v : Fin k) (l : Fin p) : Col p :=
  ⟨t.val+1, j.val, pos t v, l⟩

private theorem row_ok (m : ℕ) (x : Grid p k) : RowOK (cuts k) p (m+p*k) (row x) := by
  refine ⟨fun _ _ h ↦ pos_mono h _ _, ?_, ?_⟩
  · intro i
    exact (pos_lt i (x i)).trans_le
      ((Nat.mul_le_mul_right k i.isLt).trans (Nat.le_add_left _ _))
  · intro t ht htp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    let i : Fin p := ⟨j,htp⟩
    exact ⟨i, (pos_block i i _).mpr rfl⟩

private theorem col_ok {a : ℕ → ℕ} (m : ℕ) (ha : ∀ t : Fin p, w ≤ a (t.val+1))
    (t : Fin p) (j : Fin w) (v : Fin k) (l : Fin p) :
    ColOK (cuts k) p (m+p*k) a (col t j v l) :=
  ⟨t.isLt, j.isLt.trans_le (ha t), (pos_lt t v).trans_le
    ((Nat.mul_le_mul_right k t.isLt).trans (Nat.le_add_left _ _)),
    fun _ ↦ (pos_block t t v).mpr rfl⟩

abbrev Address (p k w : ℕ) := Fin p × Fin w × Fin p × Fin k × Fin p

def address (z : Address p k w) : Var p :=
  (z.1.val+1, z.2.1.val, pos z.2.2.1 z.2.2.2.1, z.2.2.2.2)

private theorem address_injective : Function.Injective (@address p k w) := by
  rintro ⟨t,j,i,v,l⟩ ⟨t',j',i',v',l'⟩
  simp [address, pos_eq, Fin.ext_iff]
  tauto

variable (b d : Fin p → Fin w → Grid p k)

def cell (t : Fin p) (j : Fin w) (i : Fin p) (v : Fin k) (a : Fin p) : ℤ :=
  if a = t then (if v = d t j i then 1 else 0)
  else (if i = a ∧ v = b t j i then 1 else 0)

noncomputable def frames : Frame p ℤ :=
  Function.extend address (fun (t,j,i,v,l) ↦ cell b d t j i v l) 0

private theorem frames_apply (t : Fin p) (j : Fin w) (i : Fin p) (v : Fin k) (a : Fin p) :
    frames b d (t.val+1, j.val, pos i v, a) = cell b d t j i v a :=
  address_injective.extend_apply _ _ (t,j,i,v,a)

/-- The p by p determinant for a selected coordinate and tile. -/
def block (y : Grid p k) (t : Fin p) (j : Fin w) (v : Fin k) (l : Fin p) :
    Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i a ↦ if a = l then (if i = t ∧ y i = v then 1 else 0)
    else if i = t then 0 else cell b d t j i (y i) a

private theorem entry_eq (y : Grid p k) (t : Fin p) (j : Fin w) (v : Fin k) (l : Fin p) :
    entry (cuts k) (frames b d) (row y) (col t j v l) = (block b d y t j v l).det := by
  unfold entry block
  congr 1
  ext i a
  simp [row, col, pos_eq, pos_block, frames_apply]

variable {b d} {x : Grid p k} {t : Fin p} {j : Fin w} {l : Fin p}
    (hx : ∀ i, i ≠ t → d t j i ≠ b t j i ∧ x i = if i = l then d t j i else b t j i)

include hx in
private theorem block_diag : IsUnit (block b d x t j (x t) l).det := by
  let M := block b d x t j (x t) l
  have h : M.submatrix id (Equiv.swap t l) = 1 := by
    ext i a
    by_cases hat : a = t
    · subst a
      by_cases hi : i = t <;> simp [M, block, Matrix.one_apply, hi]
    by_cases hal : a = l
    · subst a
      by_cases hit : i = t
      · simp [M, block, hit, Ne.symm hat]
      by_cases hil : i = l
      · subst i
        simp [M, block, cell, hat, (hx l hat).2, Ne.symm hat]
      · simp [M, block, cell, hit, hil, Ne.symm hat, (hx i hit).2, (hx i hit).1.symm]
    rw [submatrix_apply, Equiv.swap_apply_of_ne_of_ne hat hal]
    by_cases hia : i = a
    · subst i
      simp [M, block, cell, hat, hal, (hx a hat).2]
    · simp [M, block, cell, hat, hal, hia]
  have he := congrArg Matrix.det h
  rw [Matrix.det_permute', det_one] at he
  exact IsUnit.of_mul_eq_one_right _ he

include hx in
private theorem block_other {y : Grid p k} (hy : y ≠ x) : (block b d y t j (x t) l).det = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  by_cases hit : i = t
  · subst i
    apply Matrix.det_eq_zero_of_column_eq_zero l
    intro a
    by_cases ha : a = t <;> simp [block, ha, hi]
  have hm := (hx i hit).2
  by_cases hil : i = l
  · have hne : y i ≠ d t j i := by rw [hm, ite_eq_left hil] at hi; exact hi
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro a
    by_cases h : a = l
    · simp [block, h, hit]
    · have hia : i ≠ a := fun hia ↦ h (hia.symm.trans hil)
      simp [block, cell, h, hia, hne]
  · have hne : y i ≠ b t j i := by simpa [hm, hil] using hi
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro a
    by_cases hai : a = i
    · subst a
      simp [block, cell, hit, hil, hne]
    · simp [block, cell, hai, hit, hil]

end TileMatrix

open TileMatrix in
/-- A cover by tiles supplies a full k^p by k^p integral witness at the top level. -/
theorem HasTiles.unit_witness {p k w : ℕ} {a : ℕ → ℕ} (H : HasTiles p k w)
    (m : ℕ) (ha : ∀ t : Fin p, w ≤ a (t.val+1)) :
    ∃ (r : Fin (k^p) → Row p) (c : Fin (k^p) → Col p),
      (∀ i, RowOK (cuts k) p (m+p*k) (r i)) ∧
      (∀ j, ColOK (cuts k) p (m+p*k) a (c j)) ∧
      ∃ x : Frame p ℤ, IsUnit (mat (cuts k) x r c).det := by
  obtain ⟨b,d,h⟩ := H
  choose t j l hl using h
  let e : Fin (k^p) ≃ Grid p k := Fintype.equivOfCardEq (by simp [Grid])
  let r := TileMatrix.row ∘ e
  let c (i : Fin (k^p)) := TileMatrix.col (t (e i)) (j (e i)) (e i (t (e i))) (l (e i))
  refine ⟨r,c,fun i ↦ row_ok m (e i),fun _ ↦ col_ok m ha _ _ _ _,frames b d,?_⟩
  let M := mat (cuts k) (frames b d) r c
  have hM : M = Matrix.diagonal (fun i ↦ M i i) := by
    ext i u
    by_cases hi : i = u
    · simp [hi]
    rw [Matrix.diagonal_apply_ne _ hi]
    change entry _ _ _ _ = 0
    rw [show r i = TileMatrix.row (e i) from rfl]
    exact (entry_eq b d _ _ _ _ _).trans (block_other (hl (e u)) (e.injective.ne hi))
  change IsUnit M.det
  rw [hM, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  have hd := block_diag (hl (e i))
  rw [← entry_eq] at hd
  exact hd

theorem HasTiles.witness {p k w : ℕ} {a : ℕ → ℕ} (H : HasTiles p k w)
    (m : ℕ) (ha : ∀ t : Fin p, w ≤ a (t.val+1)) :
    W p (cuts k) p (m+p*k) a (k^p) := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := H.unit_witness m ha
  exact ⟨r,c,hr,hc,x,hx.ne_zero⟩

end TR31.Split
