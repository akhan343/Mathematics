module
public import SP03.FourSplitPairing

/-! Removal of all nonsplit regular points fixed by paired sign-transposes. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

def fixedT (g : Masks) (X : M) := spin g Xᵀ=X
def untwisted (X : M) := ∃ g, fixedT g X
abbrev Rest (d : I₄ → ℂ) := {x : FreeReg d // ¬untwisted x.val.val}

theorem unique_twist {X : M} (a : loose X) {g h : Masks}
    (u : fixedT g X) (b : fixedT h X) : g=h := by
  have j : spin h X=Xᵀ := by
    unfold fixedT at b
    rw [← spin_trans] at b
    simpa only [transpose_transpose] using congrArg Matrix.transpose b
  have c : g+h=0 := a _ (by rw [spin_add,j]; exact u)
  have k : ∀ x : Masks, x+x=0 := by decide +kernel
  exact add_right_cancel (c.trans (k h).symm)

theorem partition_free (v : AlgebraicIndependent ℚ d) :
    Nat.card (FreeReg d) = 8 * Nat.card (SymReg d) + Nat.card (Rest d) := by
  classical
  let P := fun x : FreeReg d => untwisted x.val.val
  let u (p : Σ g, TwReg d g) : {x // P x} := ⟨p.2.val, p.1,p.2.property⟩
  have b : Function.Bijective u := by
    constructor
    · rintro ⟨g,x⟩ ⟨h,y⟩ k
      have e : x.val=y.val := congrArg Subtype.val k
      have a : fixedT g y.val.val.val := by rw [← e]; exact x.property
      obtain rfl := unique_twist y.val.property a (show fixedT h _ from y.property)
      exact congrArg (Sigma.mk g) (Subtype.ext e)
    rintro ⟨x,g,r⟩
    exact ⟨⟨g,x,r⟩,rfl⟩
  have c : Nat.card {x // P x} = 8 * Nat.card (SymReg d) := by
    rw [← Nat.card_congr (Equiv.ofBijective u b)]
    let := fun (g : Masks) => Fintype.ofFinite (TwReg d g)
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [← Nat.card_eq_fintype_card,Change.equal v,Finset.sum_const,Finset.card_univ,
      show Nat.card Masks = 8 by rw [Nat.card_eq_fintype_card]; decide,smul_eq_mul]
  rw [← c,← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P).symm

end SP03.Triple.FourSplit
end
