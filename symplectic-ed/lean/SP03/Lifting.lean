module
public import SP03.Initial

/-! A first-order lifting criterion on a residue class of matrices.
The proof assembles compatible truncations, with no convergence assumption
on a prescribed sequence of rational exponents. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix

variable {m : ℕ} {X Y : Mat m F} {p q : ℚ} {Z : ComplexMat m}

def over (Z : ComplexMat m) (X : Mat m F) := low 0 X ∧ part 0 X = Z

theorem over.agree (x : over Z X) (y : over Z Y) (l : q ≤ 0) : part q X = part q Y := by
  rcases l.eq_or_lt with rfl|h
  · rw [x.2,y.2]
  rw [low_iff.mp x.1 _ h,low_iff.mp y.1 _ h]

structure SimpleAt (P : Mat m F → Mat m F) (Z : ComplexMat m)
    (J : Module.End ℂ (ComplexMat m)) : Prop where
  center : ∀ X, over Z X → over 0 (P X)
  line : ∀ X Y, over Z X → over Z Y → ∀ q, 0 < q → low q (X-Y) →
    part q (P X-P Y) = J (part q (X-Y))
  regular : Function.Bijective J

def through (P : Mat m F → Mat m F) (Z : ComplexMat m) (q : ℚ) (X : Mat m F) :=
  over Z X ∧ ∀ r ≤ q, part r (P X) = 0

namespace SimpleAt
variable {P : Mat m F → Mat m F} {J : Module.End ℂ (ComplexMat m)}
    (h : SimpleAt P Z J)
include h

theorem controls (x : over Z X) (y : over Z Y)
    (a : ∀ r ≤ q, part r (P X) = part r (P Y)) :
    ∀ r ≤ q, part r X = part r Y := by
  intro r l
  by_contra ne
  obtain ⟨p,b,n⟩ := leading (sub_ne_zero.mpr (show X ≠ Y by rintro rfl; exact ne rfl))
  have pos : 0 < p := lt_of_not_ge fun k => n (by rw [part_sub,x.agree y k,sub_self])
  have le : p ≤ r := le_of_not_gt fun k => ne (sub_eq_zero.mp
    ((part_sub r X Y).symm.trans (low_iff.mp b r k)))
  apply n
  apply h.regular.1
  rw [← h.line X Y x y p pos b,part_sub,a p (le.trans l),sub_self,map_zero]

theorem agree (x : through P Z q X) (y : through P Z p Y) (l : p ≤ q) :
    part p X = part p Y :=
  h.controls (q:=p) x.1 y.1 (fun r k => by rw [x.2 r (k.trans l),y.2 r k]) _ le_rfl

theorem assemble : ∃ Y, ∀ q X, through P Z q X → ∀ i ≤ q, part i Y = part i X := by
  classical
  let f (i : ℚ) := if e : ∃ X, through P Z i X then part i e.choose else 0
  have agree' (q : ℚ) (X : Mat m F) (x : through P Z q X) (i : ℚ) (l : i ≤ q) :
      f i = part i X := by
    have e : ∃ Y, through P Z i Y := ⟨X,x.1,fun r k => x.2 r (k.trans l)⟩
    rw [show f i = _ from dite_eq_left e]
    exact (h.agree x e.choose_spec l).symm
  have wf (j k : Idx m) : (Function.support (fun i => f i j k)).IsPWO := by
    rw [Set.isPWO_iff_isWF,Set.isWF_iff_no_descending_seq]
    intro g down sub
    have nz : f (g 0) j k ≠ 0 := sub 0
    have e : ∃ X, through P Z (g 0) X := by
      by_contra bad
      simp [f,bad] at nz
    obtain ⟨X,x⟩ := e
    apply Set.isWF_iff_no_descending_seq.mp (X j k).isWF_support g down
    intro n
    have a : f (g n) j k ≠ 0 := sub n
    rw [agree' _ _ x _ (down.antitone (Nat.zero_le n))] at a
    exact a
  refine ⟨of fun j k => (⟨fun i => f i j k,wf j k⟩ : F),fun q X x i l => ?_⟩
  exact agree' _ _ x _ l

theorem lift : ∃! X, over Z X ∧ P X = 0 := by
  obtain ⟨Y,best⟩ := h.assemble
  have d : over Z (datum Z) := ⟨datum_low _,part_data _⟩
  have t : through P Z 0 (datum Z) :=
    ⟨d, fun r l => ((h.center _ d).agree (Y:=0) ⟨by intro; intros; rfl,part_zero _⟩ l).trans (part_zero _)⟩
  have y : over Z Y := by
    refine ⟨low_iff.mpr fun r l => ?_,(best _ _ t _ le_rfl).trans d.2⟩
    rw [best _ _ t r l.le,low_iff.mp d.1 _ l]
  have trueY : P Y = 0 := by
    by_contra ne
    obtain ⟨q,b,n⟩ := leading ne
    have pos : 0 < q := by
      by_contra! e
      rcases e.eq_or_lt with rfl|l
      · exact n (h.center Y y).2
      exact n (low_iff.mp (h.center Y y).1 _ l)
    obtain ⟨H,s⟩ := h.regular.2 (-part q (P Y))
    let W := Y + mono q H
    have delta : W-Y = mono q H := add_sub_cancel_left Y _
    have w : over Z W := ⟨y.1.add ((mono_low _ _).mono pos.le),by
      rw [show W = Y + mono q H from rfl,part_add,low_iff.mp (mono_low _ _) _ pos,add_zero,y.2]⟩
    have sol : through P Z q W := by
      refine ⟨w,fun r l => ?_⟩
      rcases lt_or_ge 0 r with rpos|k
      · have u : low r (W-Y) := delta.symm ▸ (mono_low _ _).mono l
        have e := h.line W Y w y r rpos u
        rw [part_sub,delta,sub_eq_iff_eq_add] at e
        rw [e]
        rcases l.eq_or_lt with rfl|sm
        · rw [part_mono,s,neg_add_cancel]
        rw [low_iff.mp (mono_low _ _) _ sm,low_iff.mp b _ sm,map_zero,zero_add]
      rcases k.eq_or_lt with rfl|sm
      · exact (h.center _ w).2
      exact low_iff.mp (h.center _ w).1 _ sm
    have l : H = 0 := by
      have k := congrArg (part q) delta
      rw [part_sub,part_mono,← best q W sol q le_rfl,sub_self] at k
      exact k.symm
    rw [l,map_zero,eq_neg_iff_add_eq_zero,zero_add] at s
    exact n s
  refine ⟨Y,⟨y,trueY⟩,fun X x => part_ext fun q => ?_⟩
  exact h.controls (q:=q) x.1 y (fun _ _ => by rw [x.2,trueY]) _ le_rfl
end SimpleAt
end SP03.Series
end
