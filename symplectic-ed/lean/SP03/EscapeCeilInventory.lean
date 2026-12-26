module
public import SP03.EscapeCeilEquality

/-! Counting the four labelled rates separately. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil.Grid
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss
open SP03.Series.Jet.Combined
set_option maxHeartbeats 1900000
variable {d : I → ℂ} {V U : M} {q r : ℚ} {X : HF} {s k : ℕ}

def number (r : ℚ) := ∑ x : Jobs, if pace x = r then mult x else 0

theorem numbers : number (pole 1 1) = 16 ∧ number (pole 3 1) = 144 ∧
    number (pole 2 1) = 128 ∧ number (pole 4 3) = 128 := by
  decide +kernel

theorem label_card (r : ℚ) :
    Nat.card {z : Labels // pace z.1 = r} = number r := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    Fintype.sum_sigma]
  unfold number
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : pace i = r <;> simp [e]

def atRate (r : ℚ) (q : ℚ) := q = r

theorem retains (y : ConicPart d V allOrders) (l : low q y.val.val.val)
    (n : part q y.val.val.val ≠ 0) : ∃ p, Carry d p (atRate q) y.val.val.val := by
  obtain ⟨p,r,_,t,g,j,c⟩ := y.property
  exact ⟨p,r,same_rate g j l n,t,g,j,c⟩

theorem rate_lower (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (r : ℚ) :
    number r ≤ 8 * Nat.card (Group d V base (atRate r)) := by
  obtain ⟨U,k,g,inj,t,_⟩ := labelled_ray a
  rw [between_rays k h,← partition a k,← label_card]
  let := esc_finite a k
  let j : {z : Labels // pace z.1 = r} → ConicPart d U (atRate r) :=
    fun z => ⟨(g z.val).val,by
      have e := t z.val
      rw [z.property] at e
      exact retains (g z.val) e.1 e.2⟩
  exact Nat.card_le_card_of_injective j fun _ _ v =>
    Subtype.ext (inj (Subtype.ext (congrArg (fun x : ConicPart d U (atRate r) => x.val) v)))

theorem four_lower (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    2 ≤ Nat.card (Group d V base (atRate (pole 1 1))) ∧
    18 ≤ Nat.card (Group d V base (atRate (pole 3 1))) ∧
    16 ≤ Nat.card (Group d V base (atRate (pole 2 1))) ∧
    16 ≤ Nat.card (Group d V base (atRate (pole 4 3))) := by
  have b := rate_lower a h (pole 1 1)
  have c := rate_lower a h (pole 3 1)
  have e := rate_lower a h (pole 2 1)
  have f := rate_lower a h (pole 4 3)
  obtain ⟨_,_,_,_⟩ := numbers
  omega

theorem rate_upper (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (b : Nat.card (Local d V) ≤ 52) (r : ℚ) :
    8 * Nat.card (Group d V base (atRate r)) ≤ number r := by
  obtain ⟨U,k,t⟩ := labelled_ray a
  obtain ⟨g,v,_⟩ := complete_labels a k t ((between_rays h k base allOrders).trans_le b)
  rw [between_rays k h,← partition a k,← label_card]
  let l : ConicPart d U (atRate r) → ConicPart d U allOrders :=
    fun x => ⟨x.val,by
      obtain ⟨p,q,_,t,m,n,o⟩ := x.property
      exact ⟨p,q,trivial,t,m,n,o⟩⟩
  let j : ConicPart d U (atRate r) → {z : Labels // pace z.1 = r} :=
    fun y => ⟨g.symm (l y),by
      obtain ⟨p,q,e,_,m,n,_⟩ := y.property
      have w := v (g.symm (l y))
      rw [Equiv.apply_symm_apply] at w
      exact (same_rate w.1 w.2 m n).trans e⟩
  exact Nat.card_le_card_of_injective j fun _ _ x =>
    Subtype.ext (congrArg (fun y : ConicPart d U allOrders => y.val)
      (g.symm.injective (congrArg Subtype.val x)))

theorem test_upper {N L : ℕ} (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (b : Nat.card (Local d V) ≤ 52) (z : Size s k N L) :
    8 * Nat.card {B : Fin N → M // Feasible d V s k L B} ≤ number (pole s k) := by
  rw [← exact_count (h.joint a) z]
  let := esc_finite a h
  let j : {X // Good d V s k X} → Group d V base (atRate (pole s k)) :=
    fun x => ⟨⟨⟨x.val,x.property.1⟩,
      fun l => x.property.2.2.1 (low_iff.mp l _ (pole_neg z.period z.depth))⟩,pole s k,rfl,
      pole_neg z.period z.depth,x.property.2.1,x.property.2.2.1,x.property.2.2.2.1⟩
  have g : Function.Injective j := fun _ _ e =>
    Subtype.ext (congrArg (fun x => x.val.val.val) e)
  exact (Nat.mul_le_mul_left 8 (Nat.card_le_card_of_injective j g)).trans (rate_upper a h b _)

#print axioms numbers
#print axioms four_lower
#print axioms test_upper

end SP03.Series.EscapeCeil.Grid
end
