module
public import SP03.FlowOrbitLift

/-! Symmetry tests and injection into the unlabeled quotient for asymmetric free orbits. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowFreeOrbit
open Matrix Matching
set_option maxHeartbeats 1400000

variable {n : ℕ} {d₀ d : Idx 4 → ℂ} {X : ComplexMat 4}

def spot (X : ComplexMat 4) (s : Bool) :=
  if s then X (.inl 1) (.inl 0) else X (.inl 0) (.inl 1)

theorem spin_sq (g : Masks) (X : ComplexMat 4) (s : Bool) :
    (spot (spin g X) s)^2 = (spot X s)^2 := by
  have a (i) : (sg g i)^2=1 := by rw [sq]; exact Census.sign_square _
  cases s <;> simp [spot,spin_entry,mul_pow,a]

theorem mirror_spot (X : ComplexMat 4) (s : Bool) :
    spot (mirror X) s = spot X s := by
  cases s <;> simp [spot,mirror,parity]

theorem no_transpose (k : (spot X false)^2 ≠ (spot X true)^2) : ¬ untwisted X := by
  rintro ⟨g,p⟩
  apply k
  calc
    _ = (spot (spin g Xᵀ) false)^2 := by rw [show spin g Xᵀ=X from p]
    _ = (spot Xᵀ false)^2 := spin_sq _ _ _
    _ = _ := rfl

theorem no_mirror (h : ∀ j : Fin 3, X (.inl 0) (.inl j.succ) ≠ 0)
    (b : X (.inl 0) (.inr 3) ≠ 0)
    (k : (spot X false)^2 ≠ (spot X true)^2) (g : Big) :
    mirror X ≠ bigAct g X := by
  intro e
  rw [bigAct] at e
  split at e
  · have t := congrArg (fun Y : ComplexMat 4 => Y (.inl 0) (.inl 3)) e
    have w := congrArg (fun Y : ComplexMat 4 => Y (.inl 0) (.inr 3)) e
    simp only [spin_entry,mirror,parity,mul_diagonal,diagonal_mul,Sum.elim_inl,Sum.elim_inr,
      one_mul,mul_one,mul_neg_one] at t w
    have r : sg g.1 (.inl 3) = sg g.1 (.inr 3) := rfl
    rw [r] at t
    have a : sg g.1 (.inl 0) * sg g.1 (.inr 3) = 1 := by
      apply mul_right_cancel₀ (h 2)
      rw [mul_right_comm,one_mul]
      exact t.symm
    rw [mul_right_comm,a,one_mul] at w
    exact b (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp w.symm))
  have t := congrArg (fun Y => (spot Y false)^2) e
  rw [mirror_spot,spin_sq] at t
  exact k t

def otherPoint (p : Good d X)
    (h : ∀ j : Fin 3, X (.inl 0) (.inl j.succ) ≠ 0) (b : X (.inl 0) (.inr 3) ≠ 0)
    (k : (spot X false)^2 ≠ (spot X true)^2) : (restExtra d).Other := by
  refine ⟨⟨⟨⟨X,p⟩,FlowOrbit.support_free h⟩,no_transpose k⟩,?_⟩
  rintro ⟨g,e⟩
  exact no_mirror h b k g (congrArg (fun Y : Rest d => Y.val.val.val) e)

/-- The square of the 01 entry of any transform is either the square of 01 or of 10. -/
theorem transform (x : (restExtra d).Other) (g : Big × ZMod 2) :
    ∃ s, (spot (g +ᵥ x).val.val.val.val false)^2 = (spot x.val.val.val.val s)^2 := by
  let Y := x.val.val.val.val
  have h : (g +ᵥ x).val.val.val.val = bigAct g.1 (if g.2=0 then Y else mirror Y) := by
    change bigAct g.1 ((if g.2=0 then x.val else (restExtra d).f x.val).val.val.val) = _
    split <;> rfl
  rw [h,bigAct]
  split
  · refine ⟨false,?_⟩
    rw [spin_sq]; split <;> simp [mirror_spot,Y]
  refine ⟨true,?_⟩
  rw [spin_sq]
  change (spot (if g.2=0 then Y else mirror Y) true)^2=_
  split <;> simp [mirror_spot,Y]

theorem specialize (X : Fin n → ComplexMat 4) (g : ∀ i, Good d (X i))
    (h : ∀ i, ∀ j : Fin 3, X i (.inl 0) (.inl j.succ) ≠ 0)
    (b : ∀ i, X i (.inl 0) (.inr 3) ≠ 0)
    (s : Function.Injective (fun p : Fin n × Bool => (spot (X p.1) p.2)^2)) :
    n ≤ Census32.Z d := by
  have k (i) : (spot (X i) false)^2 ≠ (spot (X i) true)^2 :=
    s.ne (a₁:=(i,false)) (a₂:=(i,true)) (by simp)
  let a (i) := otherPoint (g i) (h i) (b i) (k i)
  let r (i) : (restExtra d).Unlabeled := Quotient.mk _ (a i)
  have ir : Function.Injective r := by
    intro i j e
    obtain ⟨u,q⟩ := Quotient.exact e
    obtain ⟨t,w⟩ := transform (a j) u
    change u +ᵥ a j=a i at q
    rw [q] at w
    exact congrArg Prod.fst (s (a₁:=(i,false)) (a₂:=(j,t)) w)
  simpa only [Census32.Z,Nat.card_fin] using Nat.card_le_card_of_injective _ ir

end SP03.Triple.FourSplit.FlowFreeOrbit

