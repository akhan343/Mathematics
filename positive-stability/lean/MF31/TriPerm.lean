module
public import MF31.TriHomotopy
@[expose] public section
namespace MF31.Cube.Ternary
noncomputable section
open Function
variable {m : ℕ}

variable (τ : Equiv.Perm (Axis m))

def pull (w : Test m) : Test m := fun l => w (l.map τ)

theorem tr_perm (c : Cell m) (i : Axis m) (b : Seg → Seg) :
    tr i b (c ∘ τ) = tr (τ i) b c ∘ τ := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  simp [hj]

def Related (f g : Form m) : Prop := ∀ c w, f (c ∘ τ) (pull τ w) = g c w

theorem rel_bd {f g : Form m} (h : Related τ f g) : Related τ (bd f) (bd g) := by
  intro c w
  rw [bd_apply,bd_apply]
  apply Fintype.sum_equiv τ
  intro i
  have e : ins i (pull τ w) = pull τ (ins (τ i) w) := rfl
  rw [diff_apply,diff_apply,e,tr_perm,tr_perm,h,h]

theorem rel_co (F : Point m → Point m) (hs : ∀ x, F (x ∘ τ) = F x) (k : ℕ) :
    Related τ (cochain F k) (cochain F k) := by
  induction k with
  | zero => intro c w; rfl
  | succ k ih =>
    rw [cochain]
    apply rel_bd
    intro c w
    have eq : sign F k (c ∘ τ) ↔ sign F k c := by
      unfold sign
      rw [show ctr (c ∘ τ) = ctr c ∘ τ from rfl, hs]
    simp only [eq]
    split
    · apply ih
    rfl

theorem rel_cuts (l : List (Axis m)) {f g : Form m} (h : Related τ f g) :
    Related τ (applyCuts l f) (applyCuts (l.map τ) g) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro c w
    change cut3 i (applyCuts l f) (c ∘ τ) (pull τ w) = cut3 (τ i) (applyCuts (l.map τ) g) c w
    simp only [cut3,comp_apply,tr_perm]
    split
    · exact ih c w
    simp only [AddMonoidHom.add_apply,ih _ _]

theorem degree_perm (F : Point m → Point m) (hs : ∀ x, F (x ∘ τ) = F x)
    (n : ℕ) (w : Test m) : degree n F (pull τ w) = degree n F w := by
  have hp : ((List.finRange (m+2)).map τ).Perm (List.finRange (m+2)) := by
    apply List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map τ.injective)
      (List.nodup_finRange _)|>.mpr
    intro i
    simp [τ.surjective i]
  have hrel (f : Form m) (hf : Related τ f f) : Related τ (mesh n f) (mesh n f) := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      have h := rel_cuts τ (List.finRange (m+2)) ih
      rw [apply_perm _ hp] at h
      exact h
  exact hrel _ (rel_co τ F hs _) whole w
end
end MF31.Cube.Ternary
