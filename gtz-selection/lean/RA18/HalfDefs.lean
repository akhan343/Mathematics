module
public import RA18.Flat
@[expose] public section
open Matrix Finset
noncomputable section
namespace RA18.Half
variable {M N k : ℕ}

def sgn (b : Bool) : ℝ := if b then 1 else -1

def miss (S : Finset (Fin M × Bool)) :=
  univ.filter fun i => (i,true) ∉ S ∧ (i,false) ∉ S

def both (S : Finset (Fin M × Bool)) :=
  univ.filter fun i => (i,true) ∈ S ∧ (i,false) ∈ S

abbrev Aux (N : ℕ) := (Fin N ⊕ Fin N) × Bool

def aux (W : Frame (Fin N) k) (a d : ℝ) (y z : Fin N → ℝ) (w : Fin k → ℝ)
    (p : Aux N) : ℝ :=
  Sum.elim (fun j => a*y j + sgn p.2*d*z j)
    (fun j => a*z j + sgn p.2*(W *ᵥ w) j) p.1

def main (c : Fin M → ℝ) (g : Fin M → Fin N) (x : Fin M → ℝ) (y : Fin N → ℝ)
    (p : Fin M × Bool) : ℝ := x p.1 + sgn p.2 * c p.1 * y (g p.1)

def groups (c : Fin M → ℝ) (g : Fin M → Fin N) (d : ℝ) : Prop :=
  ∀ j, ∑ i ∈ univ.filter (fun i => g i = j), (c i)^2 = d^2

def FlatAt (D : ℕ) (B : ℝ) : Prop :=
  ∀ V : Frame (Fin (2*D)) D, ortho V → (∀ i, (V * Vᵀ) i i = 1/2) →
    Uniform.Wins V (2*B)

end RA18.Half
