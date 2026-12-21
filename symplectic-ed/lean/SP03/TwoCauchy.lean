module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases

/-! A coefficient proof of the two-by-two Cauchy identity, with a bound on
both summation indices in a truncated product. -/
@[expose] public section
namespace SP03.Two

/-- The four geometric series for ac, ad, bc, bd, at prescribed exponents. -/
def Rect (a b c d : ℕ) := {x : ℕ × ℕ × ℕ × ℕ //
    x.1 + x.2.1 = a ∧ x.2.2.1 + x.2.2.2 = b ∧
    x.1 + x.2.2.1 = c ∧ x.2.1 + x.2.2.2 = d}

/-- The product (abcd)^e h_k(a,b) h_k(c,d), summed over e,k. -/
def Complete (a b c d : ℕ) := {x : ℕ × ℕ × ℕ × ℕ //
    x.2.2.1 ≤ x.2.1 ∧ x.2.2.2 ≤ x.2.1 ∧
    x.1 + x.2.2.1 = a ∧ x.1 + (x.2.1-x.2.2.1) = b ∧
    x.1 + x.2.2.2 = c ∧ x.1 + (x.2.1-x.2.2.2) = d}

def rectEquiv (a b c d : ℕ) : Rect a b c d ≃ Complete a b c d where
  toFun x := by
    rcases x with ⟨⟨r,s,t,u⟩, h⟩
    refine ⟨(min r u, a+b-2*min r u, a-min r u, c-min r u), ?_⟩
    dsimp at *
    omega
  invFun x := by
    rcases x with ⟨⟨e,k,p,q⟩, h⟩
    refine ⟨(e+(a-d), a-(e+(a-d)), c-(e+(a-d)), e+(d-a)), ?_⟩
    dsimp at *
    omega
  left_inv := by
    rintro ⟨⟨r,s,t,u⟩,h⟩
    change r+s=a ∧ t+u=b ∧ r+t=c ∧ s+u=d at h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    omega
  right_inv := by
    rintro ⟨⟨e,k,p,q⟩,h⟩
    change p ≤ k ∧ q ≤ k ∧ e+p=a ∧ e+(k-p)=b ∧ e+q=c ∧ e+(k-q)=d at h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    omega

theorem cauchy_coefficient (a b c d : ℕ) :
    Nat.card (Rect a b c d) = Nat.card (Complete a b c d) :=
  Nat.card_congr (rectEquiv a b c d)

theorem cauchy_bounds {a b c d n m : ℕ} (x : Complete a b c d)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ m) (hd : d ≤ m) :
    x.val.1 ≤ min n m ∧ x.val.2.1 ≤ 2 * (min n m - x.val.1) := by
  rcases x with ⟨⟨e,k,p,q⟩, h⟩
  change p ≤ k ∧ q ≤ k ∧ e+p=a ∧ e+(k-p)=b ∧ e+q=c ∧ e+(k-q)=d at h
  dsimp
  omega

end SP03.Two
