module
public import TR31.OrbitFirst
public import TR31.ChainPlan

/-! Recursive shape of the transferred cluster in the first summand. -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module Large
open Transfer (inside front)
variable {p n : ℕ}

inductive Nested (p : ℕ) : {n : ℕ} → Space (p+1) n → Prop
  | base {n : ℕ} {U : Space (p+1) n} (hn : n = p+1+4)
      (hu : finrank ℂ U = cluster (p+1) 4) : Nested p U
  | extra {n : ℕ} {U : Space (p+1) (n+1)} {X : Space (p+1) n} {Y : Space p n}
      (g : Auto (n+1)) (hX : Nested p X)
      (hu : finrank ℂ U = cluster (p+1) (n+1-(p+1)))
      (hY : finrank ℂ Y = 3*(p+1))
      (hx : X.map (inside (p+1) n) ≤ move g U)
      (hy : Y.map (front p n) ≤ move g U) : Nested p U

theorem Nested.width {U : Space (p+1) n} (hu : Nested p U)
    {b : ℕ} (hn : n=p+1+b) : finrank ℂ U = cluster (p+1) b := by
  cases hu with
  | base ht h => rwa [show b=4 by omega]
  | @extra m _ _ _ _ _ h _ _ _ => rwa [show b = m+1-(p+1) by omega]

theorem Nested.peel {U : Space (p+1) (n+1)} (hu : Nested p U) (hn : p+1+4 ≤ n) :
    ∃ g : Auto (n+1), ∃ X : Space (p+1) n, ∃ Y : Space p n,
      Nested p X ∧ finrank ℂ Y = 3*(p+1) ∧
      X.map (inside (p+1) n) ≤ move g U ∧ Y.map (front p n) ≤ move g U := by
  cases hu with
  | base ht _ => omega
  | extra g h _ hY hx hy => exact ⟨g,_,_,h,hY,hx,hy⟩

end TR31.Orbit

namespace TR31.Transfer
open Orbit (Space Nested Pure move)

/-- Geometry needed to start the chain with exterior degree k+2 and ambient
dimension n+2. The right child avoids the next coordinate after a basis change. -/
def ChainTriple (k n : ℕ) : Prop :=
  ∃ (z : Three (k+2) (n+2)) (X : Space (k+2) (n+1)) (Y : Space (k+1) (n+1)),
    X ≤ (tangent z).map (forget _ _) ∧ Y.map (front _ _) ≤ tangent z ∧
    Nested (k+1) X ∧ ∃ g, Pure (move g Y) (3*(k+2)+1) 0

def FourNeeds : Prop := ∀ {q : ℕ}, 6 ≤ q → ChainTriple 2 (q+2)

end TR31.Transfer
