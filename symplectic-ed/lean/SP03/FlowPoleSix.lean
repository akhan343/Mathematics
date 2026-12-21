module
public import SP03.FlowPoleSigns

/-! Six representatives for the 144 prescribed initial lines. The signs
of square roots, the conic orientation, the eigenvalue and the side are
all absorbed by orthogonal symplectic or antisymplectic transformations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge Triple
set_option maxHeartbeats 2800000
variable {d : I → ℂ}

theorem sign_blade (g : Mask) (x y z : ℂ) (i j : Fin 4) :
    mask g i * blade 1 x y z i j * mask g j =
    factor g * blade (signBit g.1) x (signBit g.2.1*y) (signBit g.2.2*z) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [mask,factor,blade,six] <;> ring_nf <;> simp [sq_sign]

theorem sign_family (d : I → ℂ) (g : Mask) (x y z : ℂ) :
    signs g (family d Complex.I 1 x y z) =
      factor g • family d Complex.I (signBit g.1) x (signBit g.2.1*y) (signBit g.2.2*z) := by
  rw [family,family,blocks_lift d Complex.I_mul_I,blocks_lift d Complex.I_mul_I]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [signs,D,pair,invB,pull,undoMat]
  · linear_combination
      (1 * (minus d i)⁻¹ * (scaleRoot d i)⁻¹ * (scaleRoot d j)⁻¹) * sign_blade g x y z i j
  · linear_combination
      (Complex.I * AlgBridge.ratio d j * (minus d i)⁻¹ * (scaleRoot d i)⁻¹ * (scaleRoot d j)⁻¹) * sign_blade g x y z i j
  · linear_combination
      (Complex.I * (minus d i)⁻¹ * (scaleRoot d i)⁻¹ * (scaleRoot d j)⁻¹) * sign_blade g x y z i j
  · linear_combination
      (AlgBridge.ratio d j * (minus d i)⁻¹ * (scaleRoot d i)⁻¹ * (scaleRoot d j)⁻¹) * sign_blade g x y z i j

theorem flip_family (d : I → ℂ) (t x y z : ℂ) :
    mirror (family d Complex.I t x y z) = family d (-Complex.I) t x y z := by
  rw [family,family,blocks_lift d Complex.I_mul_I,
    blocks_lift d (show -Complex.I * -Complex.I= -1 by rw [neg_mul_neg,Complex.I_mul_I])]
  ext i j
  cases i <;> cases j <;> simp [mirror,parity]

/-- Three marked indices, two stationary values and one trace value. -/
abbrev Kind := Fin 3 ⊕ (Bool ⊕ Unit)

theorem kind_card : Nat.card Kind = 6 := by simp [Kind]

def rep : Kind → Label
  | .inl i => .inl (i,true)
  | .inr i => .inr (i,true,true)

def index : Label → Kind
  | .inl (i,_) => .inl i
  | .inr (i,_,_) => .inr i

def sy : Label → Bool
  | .inl (i,s) => if i=2 then s else true
  | .inr (_,a,_) => a
def sz : Label → Bool
  | .inl (i,s) => if i=2 then true else s
  | .inr (_,_,b) => b

theorem choices (D : DiagPhase.Data ℂ) (i : Label) :
    let p := xyz D (rep (index i))
    xyz D i=(p.1,signBit (sy i)*p.2.1,signBit (sz i)*p.2.2) := by
  rcases i with ⟨i,s⟩|⟨i,a,b⟩
  · fin_cases i <;> simp [xyz,rep,index,sy,sz,marked,phaseBit,signBit]
  cases a <;> cases b <;> simp [xyz,rep,index,sy,sz,choice,signBit]

def standard (d : I → ℂ) (i : Kind) := raw d true true (rep i)
def select (t : Bool) (i : Label) : Mask := (t,sy i,sz i)

theorem sign_raw (d : I → ℂ) (t : Bool) (i : Label) :
    signs (select t i) (standard d (index i)) = factor (select t i) • raw d true t i := by
  rw [standard,raw,raw,show phaseBit true=Complex.I by simp [phaseBit,signBit],
    show signBit true=1 from rfl]
  dsimp only
  rw [sign_family,choices (data d) i]
  rfl

theorem flip_raw (d : I → ℂ) (t : Bool) (i : Label) :
    mirror (raw d true t i)=raw d false t i := by
  rw [raw,raw,show phaseBit true=Complex.I by simp [phaseBit,signBit],
    show phaseBit false = -Complex.I by simp [phaseBit,signBit]]
  exact flip_family _ _ _ _ _

theorem rep_rate (i : Label) : rateL (rep (index i)) = rateL i := by
  rcases i with ⟨i,s⟩|⟨j|j,a,b⟩ <;> rfl

end SP03.Series.DiagPhase.FlowPole
end
