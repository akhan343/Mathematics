module
public import TR31.OrbitNode
public import TR31.LayerCheck

/-! A computable test for a list with an initial segment certified by
ordinary secant ranks. Occupancy zero contributes no constraint. -/

@[expose] public section
namespace TR31.Node

def promoted (u : Node) (k : ℕ) : ℕ :=
  (u.sizes.map fun z => (if k < z.1 then 1 else 0)*z.2).sum

def layerSum (u : Node) (d : ℕ) : ℕ :=
  (u.sizes.map fun z => (if d ≤ z.1 then z.1 else 0)*z.2).sum

def occupiedMax (u : Node) : ℕ :=
  (u.sizes.map fun z => if z.2 = 0 then 0 else z.1).foldr max 0

def fits (p n : ℕ) (g : List ℕ) : Prop :=
  g ⊆ tangent p n ∨ Binary.complement n g ⊆ tangent (n-p) n

instance (p n : ℕ) (g : List ℕ) : Decidable (fits p n g) := by
  unfold fits
  infer_instance

def promoteCheck (u : Node) (k : ℕ) : Bool :=
  decide (promoted u k * (u.a*(u.n-u.a)+1) ≤ Layered.fast u.n u.a) &&
  u.extra.all (fun z => decide (z.2 = 0 ∨ z.1.length ≤ k ∨ fits u.a u.n z.1)) &&
  u.sizes.all (fun z =>
    let w := layerSum u z.1
    decide (z.2 = 0 ∨ k < z.1 ∨ w ≤ z.1 ∨
      w-z.1+(z.1-1)*occupiedMax u < Layered.fast u.n u.a))

end TR31.Node
