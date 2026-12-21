module
public import SP03.AlgBridgeMarked

/-! Exact number of one-mark projective lines in the two eigenspace sectors. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole

variable {d : Idx 4 → ℂ} {e t : ℂ}

def signBit (b : Bool) : ℂ := if b then 1 else -1
def phaseBit (b : Bool) : ℂ := signBit b*Complex.I
abbrev Choices := Bool × Bool × Bool × Bool

def point (d : Idx 4 → ℂ) (w : Choices) :=
  turn w.1 (family d (phaseBit w.2.1) (signBit w.2.2.1) 1 (phaseBit w.2.2.2) 0)

theorem sq_sign (b : Bool) : signBit b^2=1 := by cases b <;> simp [signBit]
theorem sq_phase (b : Bool) : phaseBit b*phaseBit b= -1 := by
  rw [phaseBit,mul_mul_mul_comm,← pow_two,sq_sign,one_mul,Complex.I_mul_I]

theorem signBit_inj : Function.Injective signBit := by
  intro b c h
  cases b <;> cases c <;> first | rfl | norm_num [signBit] at h

theorem phaseBit_inj : Function.Injective phaseBit := by
  intro b c h
  exact signBit_inj (mul_right_cancel₀ Complex.I_ne_zero h)

theorem sign_exists (h : t^2=1) : ∃ b, signBit b=t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show t^2=(1:ℂ)^2 by rw [h,one_pow]) with p|p
  · exact ⟨true,p.symm⟩
  exact ⟨false,p.symm⟩

theorem phase_exists (h : e*e= -1) : ∃ b, phaseBit b=e := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show e^2=Complex.I^2 by rw [Complex.I_sq,pow_two,h]) with p|p
  · exact ⟨true,by simp [phaseBit,signBit,p]⟩
  exact ⟨false,by simp [phaseBit,signBit,p]⟩

def line (W : ComplexMat 4) := Submodule.span ℂ ({W} : Set (ComplexMat 4))

def markedLines (d : Idx 4 → ℂ) :=
  {p | ∃ W, Sector d W ∧ first W=0 ∧ line W=p}

theorem lines_inj (a : AlgebraicIndependent ℚ d) :
    Function.Injective (fun w : Choices => line (point d w)) := by
  rintro ⟨b,e,t,g⟩ ⟨b',e',t',g'⟩ h
  obtain ⟨c,k⟩ := Submodule.span_singleton_eq_span_singleton.mp h.symm
  obtain ⟨u,v,x,y⟩ := oriented_eq a (sq_phase e) (sq_sign t) (sq_phase e')
    (sq_sign t') (sq_phase g) (sq_phase g') (b:=b) (b':=b') (c:=(c : ℂ)) k.symm
  simp [u,phaseBit_inj v,signBit_inj x,phaseBit_inj y]

theorem lines_range (a : AlgebraicIndependent ℚ d) :
    markedLines d=Set.range (fun w : Choices => line (point d w)) := by
  ext p
  constructor
  · rintro ⟨W,h,k,rfl⟩
    obtain ⟨b,e,t,g,c,n,q,j,l,rfl⟩ := first_decompose a h k
    obtain ⟨i,rfl⟩ := phase_exists n
    obtain ⟨r,rfl⟩ := sign_exists q
    obtain ⟨s,rfl⟩ := phase_exists j
    exact ⟨(b,i,r,s),Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 c l,rfl⟩⟩
  rintro ⟨⟨b,i,r,s⟩,rfl⟩
  obtain ⟨h,j⟩ := point_valid a (sq_phase i) (sq_sign r) (sq_phase s)
  refine ⟨_,⟨turn_direction b h,b,_,sq_phase i,?_⟩,
    (first_zero a (sq_phase i) b _ _ _ _).mpr rfl,rfl⟩
  rw [turn_turn]
  exact j

theorem marked_count (a : AlgebraicIndependent ℚ d) : (markedLines d).ncard=16 := by
  rw [lines_range a,Set.ncard_range_of_injective (lines_inj a)]
  simp [Choices]

end SP03.Series.AlgBridge
end

