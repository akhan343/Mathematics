module
public import SP03.PlaneDiagonal

/-! Elimination on a single coordinate pair without division by any Gram determinant. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}



set_option maxHeartbeats 2200000 in
theorem eliminate {a b u v h s e f g t x X y Y z Z w W : ℂ}
    (na : a≠0) (nb : b≠0)
    (p₀ : x*u+X*h-Y*s=a*z) (p₁ : x*h+X*v+y*s=a*Z)
    (q₀ : y*u+Y*h+X*s=b*w) (q₁ : y*h+Y*v-x*s=b*W)
    (r₀ : z*e+Z*g-W*t=a*x) (r₁ : z*g+Z*f+w*t=a*X)
    (s₀ : w*e+W*g+Z*t=b*y) (s₁ : w*g+W*f-z*t=b*Y) :
    let L := a^2*b^2-2*a*b*(s*t)+(u*v-h^2-s^2)*(e*f-g^2-t^2)
    let i := u*e+h*g
    let j := u*g+h*f
    let k := h*e+v*g
    let l := h*g+v*f
    x*(L-b^2*i-a^2*l) + X*((a^2-b^2)*k) = 0 ∧
    x*((a^2-b^2)*j) + X*(L-b^2*l-a^2*i) = 0 := by
  let i := u*e+h*g
  let j := u*g+h*f
  let k := h*e+v*g
  let l := h*g+v*f
  let E := b*s*g-a*h*t
  let F := b*s*f+a*u*t
  let G := -b*s*e-a*v*t
  let I := a*s*g-b*h*t
  let J := a*s*f+b*u*t
  let K := -a*s*e-b*v*t
  have c₀ : x*(b*i+a*s*t-a^2*b)+X*(b*k)+y*E+Y*G=0 := by
    dsimp [i,k,E,G]
    linear_combination b*e*p₀+b*g*p₁-a*t*q₁+a*b*r₀
  have c₁ : x*(b*j)+X*(b*l+a*s*t-a^2*b)+y*F-Y*E=0 := by
    dsimp [j,l,E,F]
    linear_combination b*g*p₀+b*f*p₁+a*t*q₀+a*b*r₁
  have d₀ : y*(a*i+b*s*t-a*b^2)+Y*(a*k)-x*I-X*K=0 := by
    dsimp [i,k,I,K]
    linear_combination a*e*q₀+a*g*q₁+b*t*p₁+a*b*s₀
  have d₁ : y*(a*j)+Y*(a*l+b*s*t-a*b^2)-x*J+X*I=0 := by
    dsimp [j,l,I,J]
    linear_combination a*g*q₀+a*f*q₁-b*t*p₀+a*b*s₁
  simp only [i,j,k,l,E,F,G,I,J,K] at c₀ c₁ d₀ d₁
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero na nb)
    linear_combination (a*(h*g+v*f)+b*s*t-a*b^2)*c₀ - (a*(h*e+v*g))*c₁ -
      (b*s*g-a*h*t)*d₀-(-b*s*e-a*v*t)*d₁
  · apply mul_left_cancel₀ (mul_ne_zero na nb)
    linear_combination -(a*(u*g+h*f))*c₀ + (a*(u*e+h*g)+b*s*t-a*b^2)*c₁ -
      (b*s*f+a*u*t)*d₀+(b*s*g-a*h*t)*d₁

def evalCell (a b u v s l : ℂ) := a^2*b^2-b^2*u-a^2*v-2*a*b*s+l

theorem root_pair {a b i j k l u v s r x y : ℂ}
    (tr : u+v=i+l) (det : u*v=i*l-j*k) (occ : x≠0 ∨ y≠0)
    (c : x*(a^2*b^2-2*a*b*s+r-b^2*i-a^2*l) + y*((a^2-b^2)*k)=0)
    (e : x*((a^2-b^2)*j) + y*(a^2*b^2-2*a*b*s+r-b^2*l-a^2*i)=0) :
    evalCell a b u v s r=0 ∨ evalCell b a u v s r=0 := by
  let L := a^2*b^2-2*a*b*s+r
  have z : (L-b^2*i-a^2*l)*(L-b^2*l-a^2*i)-((a^2-b^2)*k)*((a^2-b^2)*j)=0 := by
    rcases occ with h|h
    · apply mul_left_cancel₀ h
      unfold L
      linear_combination (a^2*b^2-2*a*b*s+r-b^2*l-a^2*i)*c-((a^2-b^2)*k)*e
    · apply mul_left_cancel₀ h
      unfold L
      linear_combination (a^2*b^2-2*a*b*s+r-b^2*i-a^2*l)*e-((a^2-b^2)*j)*c
  apply mul_eq_zero.mp
  unfold L at z
  unfold evalCell
  linear_combination z + (a^2*b^2*(u+v+i+l)-(a^2+b^2)*(a^2*b^2-2*a*b*s+r))*tr +
    (a^2-b^2)^2*det

end SP03.Series.Gauge.Plane
end

