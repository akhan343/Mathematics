import RA17.Separation
import RA17.Height
import RA17.Box

/-! A numerical separation theorem for compact polynomial max-min games.
Only the bounds and the number of variables enter the recurrence. -/
namespace RA17
open MvPolynomial Cells TauCeti

def growth : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, D, H => (D,H)
  | k+1, D, H => growth k (stepD D) (stepH D H)

def denominator (a b D H : ℕ) : ℕ :=
  let t := growth b (D+2) (H+2)
  let u := growth a t.1 t.2
  radiusDen u.1 u.2

theorem denom_pos (a b D H : ℕ) : 0 < denominator a b D H := Nat.succ_pos _

noncomputable section
variable {α β : Type} {D H : ℕ}

theorem Budget.rename {p : MvPolynomial α ℤ} (h : Budget D H p) (f : α → β) :
    Budget D H (MvPolynomial.rename f p) := by
  induction h with
  | zero => rw [map_zero]; exact Budget.zero
  | one => rw [map_one]; exact Budget.one
  | neg _ ih => rw [map_neg]; exact ih.neg
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | varMul i _ ih => rw [map_mul,rename_X]; exact Budget.varMul _ ih
  | mono _ a b ih => exact ih.mono a b

theorem cut_bound {n : ℕ} (k : ℕ) {P : Family (n+k)} (hb : ∀ f ∈ P, Budget D H f) :
    ∀ f ∈ cut n k P, Budget (growth k D H).1 (growth k D H).2 f := by
  induction k generalizing D H with
  | zero => exact hb
  | succ k ih => exact ih (Projection.project hb)

def score (p : MvPolynomial (α ⊕ β) ℤ) (u : α → ℝ) (v : β → ℝ) : ℝ :=
  eval₂ (Int.castRingHom ℝ) (Sum.elim u v) p

def Wins (p : MvPolynomial (α ⊕ β) ℤ) (t : ℝ) :=
  ∃ u : α → ℝ, Box u ∧ ∀ v : β → ℝ, Box v → t < score p u v

namespace Cells

variable {a b : ℕ}

def slot (e : α ≃ Fin a) (f : β ≃ Fin b) : α ⊕ β → Fin (1+a+b) :=
  Sum.elim (fun i => back b (front 1 (e i))) (fun j => front (1+a) (f j))

def lastSlot (a b : ℕ) : Fin (1+a+b) := back b (back a (0 : Fin 1))

def pack (p : MvPolynomial (α ⊕ β) ℤ) (e : α ≃ Fin a) (f : β ≃ Fin b) : Family (1+a+b) :=
  insert (rename (slot e f) p - X (lastSlot a b))
    (Finset.univ.image fun i => X i ^ 2 - 1)

theorem pack_bound {p : MvPolynomial (α ⊕ β) ℤ} (hp : Budget D H p)
    (e : α ≃ Fin a) (f : β ≃ Fin b) :
    ∀ q ∈ pack p e f, Budget (D+2) (H+2) q := by
  intro q hq
  rw [pack, Finset.mem_insert] at hq
  rcases hq with rfl | hq
  · rw [sub_eq_add_neg]
    exact ((hp.rename _).mono (Nat.le_add_right D 2) le_rfl).add
      ((Budget.var _).neg.mono (by omega) (by omega))
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    rw [sub_eq_add_neg]
    exact ((Budget.var i).square.add (Budget.one.neg.mono (by decide) le_rfl)).mono
      (by omega) (by omega)

def move (p : MvPolynomial (α ⊕ β) ℤ) (e : α ≃ Fin a) (f : β ≃ Fin b)
    (z : Vec (1+a+b)) : Prop :=
  Box (fun i => z (slot e f (.inl i))) ∧ (Box (fun j => z (slot e f (.inr j))) →
    z (lastSlot a b) < eval₂ (Int.castRingHom ℝ) (z ∘ slot e f) p)

theorem track_move (p : MvPolynomial (α ⊕ β) ℤ) (e : α ≃ Fin a) (f : β ≃ Fin b) :
    Tracks (pack p e f) (move p e f) := by
  intro S _ hs x hx y hy h
  have hpos (q) (hq : q ∈ pack p e f) :
      (0 < (eval₂Hom (Int.castRingHom ℝ) x) q) ↔
      (0 < (eval₂Hom (Int.castRingHom ℝ) y) q) := by
    rw [← sign_eq_one_iff, ← sign_eq_one_iff]
    exact iff_of_eq (congrArg (· = 1) (hs q hq _ hx _ hy))
  have hbox (i : Fin (1+a+b)) : |x i| ≤ 1 ↔ |y i| ≤ 1 := by
    have u := hpos (X i ^ 2 - 1) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [map_sub, map_pow, eval₂Hom_X', map_one, sub_pos] at u
    rw [← sq_le_one_iff_abs_le_one, ← sq_le_one_iff_abs_le_one, ← not_lt, ← not_lt]
    exact not_congr u
  refine ⟨fun i => (hbox _).mp (h.1 i), fun hv => ?_⟩
  have u := hpos _ (Finset.mem_insert_self _ _)
  simp only [map_sub, eval₂Hom_X', eval₂Hom_rename, sub_pos] at u
  exact u.mp (h.2 fun j => (hbox _).mpr (hv j))

theorem move_join (p : MvPolynomial (α ⊕ β) ℤ) (e : α ≃ Fin a) (f : β ≃ Fin b)
    (u : Vec a) (v : Vec b) (z : Vec 1) :
    move p e f (join v (join u z)) ↔
      Box (u ∘ e) ∧ (Box (v ∘ f) → z 0 < score p (u ∘ e) (v ∘ f)) := by
  have he : join v (join u z) ∘ slot e f = Sum.elim (u ∘ e) (v ∘ f) := by
    funext i
    cases i <;> simp [slot]
  unfold move score
  rw [he]
  simp [lastSlot,slot,Function.comp_def]

theorem track_wins (p : MvPolynomial (α ⊕ β) ℤ) (e : α ≃ Fin a) (f : β ≃ Fin b) :
    Tracks (cut 1 a (cut (1+a) b (pack p e f))) (fun z => Wins p (z 0)) := by
  have hm := ((track_move p e f).allBlock b).existsBlock a
  have ht (z : Vec 1) : (∃ u : Vec a, ∀ v : Vec b, move p e f (join v (join u z))) ↔
      Wins p (z 0) := by
    simp_rw [move_join]
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨u ∘ e, (hu 0).1, fun v => ?_⟩
      simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
        (hu (v ∘ f.symm)).2
    · rintro ⟨u,hu,h⟩
      refine ⟨u ∘ e.symm, fun v => ?_⟩
      simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact ⟨hu,h _⟩
  exact fun S hS hs x hx y hy h => (ht y).mp (hm S hS hs _ hx _ hy ((ht x).mpr h))

end Cells

theorem continuous_score (p : MvPolynomial (α ⊕ β) ℤ) (u : α → ℝ) :
    Continuous (score p u) := by
  have he : Continuous (fun v : β → ℝ => Sum.elim u v) := by
    rw [continuous_pi_iff]
    intro i
    cases i with
    | inl i => exact continuous_const
    | inr j => exact continuous_apply j
  unfold score
  simp_rw [← eval_map]
  exact (continuous_eval _).comp he

theorem compact_box (β : Type) : IsCompact {v : β → ℝ | Box v} := by
  simpa [Box, abs_le] using isCompact_pi_infinite (ι := β)
    (s := fun _ => Set.Icc (-1:ℝ) 1) (fun _ => isCompact_Icc)

theorem margin {p : MvPolynomial (α ⊕ β) ℤ} (hp : Budget D H p)
    {a b : ℕ} (e : α ≃ Fin a) (f : β ≃ Fin b) (hw : Wins p 0) :
    Wins p (denominator a b D H : ℝ)⁻¹ := by
  have hd : (0:ℝ) < (denominator a b D H : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (denom_pos ..))
  obtain ⟨u,hu,h⟩ := hw
  obtain ⟨v,hv,hmin⟩ := (compact_box β).exists_isMinOn
    ⟨0, by simp [Box]⟩ (continuous_score p u).continuousOn
  let t := min (score p u v / 2) (denominator a b D H : ℝ)⁻¹
  have ht : 0 < t := lt_min (half_pos (h v hv)) hd
  apply small_interval (track_wins p e f)
    (cut_bound a (cut_bound b (pack_bound hp e f))) ht (min_le_right _ _)
  refine ⟨u,hu,fun w hw => ?_⟩
  exact lt_of_lt_of_le ((min_le_left _ _).trans_lt (half_lt_self (h v hv))) (hmin hw)

#print axioms margin
end
end RA17
