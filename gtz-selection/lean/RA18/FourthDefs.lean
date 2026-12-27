module
public import RA18.Spectral
@[expose] public section
/-! Outer-product coordinates for the weighted three-column moment method. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth

abbrev J := Fin 3
abbrev Ix := J × J
abbrev Mat := Matrix J J ℝ
abbrev Op := Matrix Ix Ix ℝ
abbrev Vec := Ix → ℝ

def flat (A : Mat) : Vec := fun ij => A ij.1 ij.2
def unflat (v : Vec) : Mat := Matrix.of fun i j => v (i,j)
def vv (v : J → ℝ) : Vec := fun ij => v ij.1 * v ij.2
def sqr (v : Vec) : Op := Matrix.of fun i j => v i * v j
def E : Vec := flat 1
def mean (R : Mat) := R.trace / 3
def dev (R : Mat) : Mat := R - (mean R) • (1 : Mat)
def bvec (R : Mat) := flat (dev R)
def usq (R : Mat) := bvec R ⬝ᵥ bvec R
def xx (R : Mat) := (mean R)^2
def mm (R : Mat) := usq R / (1 - xx R)
def ell (P : Op) (R : Mat) := (bvec R ⬝ᵥ P *ᵥ bvec R) / usq R
def enn (P : Op) (R : Mat) := ((P *ᵥ bvec R) ⬝ᵥ (P *ᵥ bvec R)) / usq R

variable {ι : Type} [Fintype ι]

def T (A : Frame ι 3) (d : ι → ℝ) : Op :=
  Matrix.of fun h k => ∑ i, d i * vv (A i) h * vv (A i) k

def K (A : Frame ι 3) (d : ι → ℝ) : Op := T A d - sqr E

def R (A : Frame ι 3) (d : ι → ℝ) : Mat :=
  Matrix.of fun j k => ∑ i, d i * A i j * A i k

def Balanced (A : Frame ι 3) (d : ι → ℝ) :=
  ∀ j k, ∑ i, d i * (A i ⬝ᵥ A i) * A i j * A i k = if j = k then 3 else 0

structure Bounds (P : Op) (C : Mat) : Prop where
  xlo : 0 ≤ xx C
  xhi : xx C ≤ 1
  mlo : 0 ≤ mm C
  ident : mm C * (1 - xx C) = usq C
  mle : mm C ≤ ell P C
  lhi : ell P C ≤ 3
  nlo : (ell P C)^2 ≤ enn P C
  nhi : enn P C ≤ 3 * ell P C
  det_le : C.det^2 ≤ (xx C - usq C / 6)^3
  trace_le : ∀ Y : Op, Y.IsSymm →
    mm C * ((Y *ᵥ bvec C) ⬝ᵥ (Y *ᵥ bvec C)) ≤ usq C * (P * Y * Y).trace
  trace_nn : ∀ Y : Op, Y.IsSymm → 0 ≤ (P * Y * Y).trace

def eps (i j k : J) : ℝ :=
  ![![![0,0,0], ![0,0,1], ![0,-1,0]],
    ![![0,0,-1], ![0,0,0], ![1,0,0]],
    ![![0,1,0], ![-1,0,0], ![0,0,0]]] i j k

def D (i j k : Ix) : ℝ := eps i.1 j.1 k.1 * eps i.2 j.2 k.2

def tri (X Y Z : Op) : ℝ :=
  ∑ i, ∑ i', ∑ j, ∑ j', ∑ k, ∑ k', D i j k * D i' j' k' * X i i' * Y j j' * Z k k'

def objective (X : Op) (C : Mat) (s : ℝ) : ℝ :=
  let V := sqr (flat C)
  tri X X X / 6 - s * (tri X X V / 2) + s^2 * (tri X V V / 4) - s^3 * C.det^2

end RA18.Fourth
