module
public import SP03.TrioRecover

/-! Sixteen repeated-spectrum centers at most. Together with the simple case this exhausts the fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}

variable {X Y : ComplexMat 3} {P Q E H : Frame 3 ℂ} {K L : Sq 2 ℂ}
variable {l : Fin 2 → ℂ}


def Rest (d : Idx 3 → ℂ) := {z : FullSupport d // ¬ Slice.Four.Admissible z.val.val}

abbrev Bits := Branch × Bool × Bool × Bool

theorem rest_upper (g : AlgebraicIndependent ℚ d) : Nat.card (Rest d)≤16 := by
  have b (z : Rest d) : Repeated d z.val.val.val :=
    (classify g z.val.val.property.1 z.val.property z.val.val.property.2).resolve_left z.property
  choose R inj data using fun z => pair_aligned g (b z)
  choose S r s t h v using fun z : Rest d × Bool => data z.1 z.2
  let key (z : Rest d × Bool) : Bits :=
    (ident (pointU (r z) (s z) (t z)),signs3 (R z.1 z.2))
  have j : Function.Injective key := by
    rintro ⟨x,a⟩ ⟨y,b⟩ k
    have c := h (x,a)
    have d := h (y,b)
    obtain ⟨u,o,e⟩ := c.invariant g d (congrArg Prod.fst k)
    rw [← u,← o,← e] at d
    have m : R x a=R y b :=
      recover_frame g c d (v (x,a)) (v (y,b)) (congrArg Prod.snd k)
    change Model _ y.val.val.val (R y b) _ _ _ _ at d
    rw [← m] at d
    have p : x=y := Subtype.ext (Subtype.ext (Subtype.ext (same_matrix g c d)))
    subst y
    rw [inj x m]
  have i := Nat.card_le_card_of_injective key j
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bits)] at i
  norm_num [Bits,Branch] at i
  omega

theorem split_count (g : AlgebraicIndependent ℚ d) :
    Nat.card (FullSupport d)=Nat.card (Simple d)+Nat.card (Rest d) := by
  classical
  let := Pole.finite_full g
  let p (z : FullSupport d) := Slice.Four.Admissible z.val.val
  let : Finite (Simple d) := by unfold Simple;infer_instance
  let : Finite (Rest d) := by unfold Rest;infer_instance
  have e : FullSupport d ≃ Simple d ⊕ Rest d := (Equiv.sumCompl p).symm
  exact (Nat.card_congr e).trans Nat.card_sum

theorem upper (g : AlgebraicIndependent ℚ d) : Nat.card (FullSupport d)≤80 := by
  rw [split_count g]
  exact Nat.add_le_add (simple_upper g) (rest_upper g)

theorem exact_three (g : AlgebraicIndependent ℚ d) :
    Nat.card (FullSupport d)=80 ∧ Nat.card (Simple d)=64 ∧ Nat.card (Rest d)=16 := by
  have i := split_count g
  have a := simple_upper g
  have b := rest_upper g
  have c := Pole.full_lower g
  omega

end Trio

end SP03.Series.Gauge.Plane
end

