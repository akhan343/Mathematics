module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-!
# Equally many coordinate lines in every direction

The four-dimensional binary cube has a perfect matching with two edges
in each direction. Increasing the alphabet by an integral factor preserves
the equal proportions. In the induction step we retain an equal number of
old lines in every direction and use the new direction at all other points.
-/

@[expose] public section
namespace TR31.Split.Lines
open Function Fintype

variable {p L : ℕ}

/-- Points of an L by ... by L grid. -/
abbrev Grid (p L : ℕ) := Fin p → Fin L

structure Balanced (c : Grid p L → Fin p) : Prop where
  constant : ∀ x a, c (update x (c x) a) = c x
  count : ∀ t, p * card {x // c x = t} = L ^ p

def binary (x : Grid 4 2) : Fin 4 :=
  if x 1 = 0 ∧ x 2 = 1 then 0
  else if x 2 = 0 ∧ x 0 = 1 then 1
  else if x 0 = 0 ∧ x 1 = 1 then 2
  else 3

theorem binary_balanced : Balanced binary where
  constant x a := by
    unfold binary
    split_ifs <;> simp_all
  count := by decide

/-- Refine each point of a balanced coloring to a cube of the same color. -/
theorem refine_grid {c : Grid p L → Fin p} (h : Balanced c)
    {B M : ℕ} (he : M = L * B) : ∃ d : Grid p M → Fin p, Balanced d := by
  let e : Fin M ≃ Fin L × Fin B := equivOfCardEq (by simp [he])
  let proj (x : Grid p M) : Grid p L := fun i ↦ (e (x i)).1
  let d (x : Grid p M) := c (proj x)
  refine ⟨d, ?_, ?_⟩
  · intro x a
    have hproj : proj (update x (d x) a) = update (proj x) (d x) (e a).1 := by
      funext i
      by_cases hi : i = d x <;> simp [proj, hi]
    change c (proj _) = _
    rw [hproj]
    exact h.constant _ _
  · intro t
    let u : Grid p M ≃ Grid p L × Grid p B :=
      (Equiv.arrowCongr (Equiv.refl _) e).trans
        (Equiv.arrowProdEquivProdArrow _ (fun _ ↦ Fin L) (fun _ ↦ Fin B))
    let v : {x // d x = t} ≃ {x // c x = t} × Grid p B :=
      { toFun := fun x ↦ (⟨(u x.val).1, x.property⟩, (u x.val).2)
        invFun := fun y ↦ ⟨u.symm (y.1.val, y.2), by
          change c (u (u.symm _)).1 = t
          rw [u.apply_symm_apply]
          exact y.1.property⟩
        left_inv := fun x ↦ Subtype.ext (u.symm_apply_apply _)
        right_inv := by
          intro y
          apply Prod.ext
          · apply Subtype.ext
            exact congrArg Prod.fst (u.apply_symm_apply _)
          · exact congrArg (@Prod.snd (Grid p L) (Grid p B)) (u.apply_symm_apply (y.1.val, y.2)) }
    rw [card_congr v, card_prod, ← Nat.mul_assoc, h.count t, he, mul_pow, card_fun, card_fin,
      card_fin]

section Extend
variable [NeZero L] {c : Grid p L → Fin p}

/-- A line is represented by its unique point with zero in its direction. -/
def roots (c : Grid p L → Fin p) (t : Fin p) : Finset (Grid p L) :=
  Finset.univ.filter fun x ↦ c x = t ∧ x t = 0

theorem root_mem {t : Fin p} {x : Grid p L} :
    x ∈ roots c t ↔ c x = t ∧ x t = 0 := by simp [roots]

theorem fiber_card (h : ∀ x a, c (update x (c x) a) = c x) (t : Fin p) :
    card {x // c x = t} = (roots c t).card * L := by
  let e : {x // c x = t} ≃ ↥(roots c t) × Fin L :=
    { toFun := fun x ↦ (⟨update x.val t 0, root_mem.mpr ⟨by
          simpa only [x.property] using h x.val 0, update_self ..⟩⟩, x.val t)
      invFun := fun y ↦ ⟨update y.1.val t y.2, by
        simpa only [(root_mem.mp y.1.property).1] using h y.1.val y.2⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by
        intro y
        apply Prod.ext
        · apply Subtype.ext
          simp [← (root_mem.mp y.1.property).2]
        · exact update_self .. }
  rw [card_congr e, card_prod, Fintype.card_coe, card_fin]

private def promote (c : Grid p L → Fin p) (R : Fin p → Finset (Grid p L))
    (x : Grid (p+1) L) : Fin (p+1) :=
  let t := c (Fin.tail x)
  if update (Fin.tail x) t 0 ∈ R t then t.succ else 0

private theorem promote_constant (h : Balanced c) (R : Fin p → Finset (Grid p L))
    (x : Grid (p+1) L) (a : Fin L) :
    promote c R (update x (promote c R x) a) = promote c R x := by
  by_cases hr : update (Fin.tail x) (c (Fin.tail x)) 0 ∈ R (c (Fin.tail x))
  · have hx : promote c R x = (c (Fin.tail x)).succ := ite_eq_left hr
    rw [hx]
    simp only [promote, Fin.tail_update_succ, h.constant, update_idem, ite_eq_left hr]
  · have hx : promote c R x = 0 := ite_eq_right hr
    rw [hx]
    simp only [promote, Fin.tail_update_zero, ite_eq_right hr]

private theorem promote_root {R : Fin p → Finset (Grid p L)}
    (hR : ∀ t, R t ⊆ roots c t) (t : Fin p) (x : Grid (p+1) L) :
    x ∈ roots (promote c R) t.succ ↔ Fin.tail x ∈ R t := by
  rw [root_mem]
  constructor
  · rintro ⟨hx, hx0⟩
    have hz : Fin.tail x t = 0 := hx0
    unfold promote at hx
    dsimp only at hx
    split at hx
    · rename_i h
      rw [Fin.succ_inj] at hx
      rwa [hx, ← hz, update_eq_self] at h
    · exact (Fin.succ_ne_zero _ hx.symm).elim
  · intro hx
    obtain ⟨hc,hz⟩ := root_mem.mp (hR _ hx)
    refine ⟨?_,hz⟩
    simp only [promote, hc, ← hz, update_eq_self, ite_eq_left hx]

private theorem promote_root_card {R : Fin p → Finset (Grid p L)}
    (hR : ∀ t, R t ⊆ roots c t) (t : Fin p) :
    (roots (promote c R) t.succ).card = L * (R t).card := by
  let e : ↥(roots (promote c R) t.succ) ≃ Fin L × ↥(R t) :=
    { toFun := fun x ↦ (x.val 0, ⟨Fin.tail x.val, (promote_root hR t _).mp x.property⟩)
      invFun := fun y ↦ ⟨Fin.cons y.1 y.2.val, (promote_root hR t _).mpr
        (by rw [Fin.tail_cons]; exact y.2.property)⟩
      left_inv := fun x ↦ Subtype.ext (Fin.cons_self_tail x.val)
      right_inv := by
        intro y
        apply Prod.ext
        · simp
        · apply Subtype.ext; simp }
  simpa using card_congr e

omit [NeZero L] in
private theorem count_zero (d : Grid (p+1) L → Fin (p+1))
    (hc : ∀ t : Fin p, (p+1) * card {x // d x = t.succ} = L ^ (p+1)) :
    (p+1) * card {x // d x = 0} = L ^ (p+1) := by
  have hs : (∑ t, card {x // d x = t}) = L ^ (p+1) := by
    simpa using Fintype.sum_fiberwise d (fun _ ↦ (1 : ℕ))
  have he := congrArg ((p+1) * ·) hs

  rw [Finset.mul_sum, Fin.sum_univ_succ] at he
  simp only [hc, Finset.sum_const, Finset.card_univ, card_fin, smul_eq_mul] at he
  rw [Nat.succ_mul p (L ^ (p+1))] at he
  omega

private theorem promote_balanced (h : Balanced c) {R : Fin p → Finset (Grid p L)}
    (hR : ∀ t, R t ⊆ roots c t)
    (hs : ∀ t, (p+1) * ((R t).card * L) = L^p) :
    Balanced (promote c R) := by
  have hc (t : Fin p) :
      (p+1) * card {x // promote c R x = t.succ} = L ^ (p+1) := by
    rw [fiber_card (promote_constant h R), promote_root_card hR, pow_succ, ← hs t]
    ring
  exact ⟨promote_constant h R, Fin.cases (count_zero _ hc) hc⟩

theorem extend_grid (hp : 1 < p) (h : Balanced c) (hL : p+1 ∣ L) :
    ∃ d : Grid (p+1) L → Fin (p+1), Balanced d := by
  let b := L^(p-1) / (p+1)
  have hb : (p+1) * (b*L) = L^p := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (hL.trans (dvd_pow_self _ (by omega : p-1 ≠ 0))),
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hle (t : Fin p) : b ≤ (roots c t).card := by
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos L)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
    have ht := h.count t
    rw [fiber_card h.constant, ← hb] at ht
    rw [ht]
    exact Nat.mul_le_mul_right _ (Nat.le_succ p)
  choose R hR hsize using fun t ↦ Finset.exists_subset_card_eq (hle t)
  exact ⟨promote c R, promote_balanced h hR (fun t ↦ by rw [hsize]; exact hb)⟩

end Extend

/-- The alphabet size may be any positive multiple of p!. -/
theorem exists_balanced (hp : 4 ≤ p) (hL : 0 < L) (hd : p.factorial ∣ L) :
    ∃ c : Grid p L → Fin p, Balanced c := by
  let : NeZero L := ⟨hL.ne'⟩
  induction p, hp using Nat.le_induction with
  | base =>
    have hd2 : 2 ∣ L := (Nat.dvd_factorial (by decide : 0 < 2) (by decide : 2 ≤ 4)).trans hd
    exact refine_grid binary_balanced (Nat.mul_div_cancel' hd2).symm
  | succ p hp ih =>
    obtain ⟨c,h⟩ := ih ((Nat.factorial_dvd_factorial (Nat.le_succ p)).trans hd)
    exact extend_grid (by omega) h ((Nat.dvd_factorial (Nat.succ_pos p) le_rfl).trans hd)

end TR31.Split.Lines
