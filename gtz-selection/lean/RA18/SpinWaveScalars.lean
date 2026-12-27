module
public import RA18.SpinSharpScalars
@[expose] public section
/-! Scalar tests coupling two different Jordan directions. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave
open Relax (Y1)
open Blend (tilt delta loss Cube)
open Sharp (adj base)

def adjust (s h x y m L : ℝ) := 2/3*h*(9/4*s^2*y*(2+h)*x*(m-3-L))

def varyY (s h y m : ℝ) :=
  2/3*h*(-9*s^2*y+3*s*(m+s*(6*y)))

def varyZ (s h a x y m : ℝ) :=
  2/3*h*(9*s^2*y*(m-3)-3*s*m*(c0 s x y+a+s*(6*y)))

def lower (s g b e M t x y m L N : ℝ) :=
  base s (7/2) b x y m L N +
  t*(slope s (7/2) x y - e/3 - (M+remQ s (7/2) 0 (g^2*x) y L)/(90*e))

def altitude (s w a g b e M t x y m L N : ℝ) :=
  adj s a t x y m L N + adjust s (w*(1-g)) x y m L +
  w*lower s g b e M t x y m L N

def coeffY (s w g b y m : ℝ) :=
  Y1 s y m + varyY s (w*(1-g)) y m - 2*w*b*s^2*(6*y)

def coeffZ (s w a g b x y m : ℝ) :=
  upZ s a x y m + varyZ s (w*(1-g)) a x y m - tilt s x y -
  w*(loss s x y m - 2*b*s^2*m*(6*y))

def radiusSq (s w a g b x y m L N : ℝ) :=
  let Y := coeffY s w g b y m
  let Z := coeffZ s w a g b x y m
  x*y*(Y^2*N+2*Y*Z*L+Z^2)

def Test (s w a g b e M t x y m L N : ℝ) :=
  0 < altitude s w a g b e M t x y m L N ∧
  radiusSq s w a g b x y m L N < (altitude s w a g b e M t x y m L N)^2

def high (x y m L N : ℝ) := ∃ a : ℝ, 0 ≤ a ∧
  Test (183/200) 0 a 0 0 (1/4) (7/2) (7/2) x y m L N

def test (u M x y m L N : ℝ) :=
  ∃ w a g b e : ℝ, 0 ≤ w ∧ 0 < e ∧
  Test (183/200) w a g b e M u x y m L N ∧ Test (183/200) w a g b e M M x y m L N

theorem flat {u M x y m L N : ℝ}
    (h : Test (183/200) 0 0 0 0 (1/4) M u x y m L N) :
    test u M x y m L N := by
  refine ⟨0,0,0,0,1/4,le_rfl,by norm_num,h,?_⟩
  simpa only [Test,altitude,adj,zero_mul,mul_zero] using h

def band0 := Cube high
def band1 := Cube (test (5/2) (7/2))
def band2 (x p l : ℝ) := Cube (test 0 (2/5)) (49/50*x) p l
def band3 (x p l : ℝ) := Cube (test (3/25-6*(1-(1-x/50))) (2/5)) (1-x/50) p l
def band4 := Cube (test (2/5) (3/2))
def band5 := Cube (test (3/2) (5/2))

end RA18.Fourth.Spin.Wave

