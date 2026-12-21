module
public import SP03.JetFrameSolve
public import SP03.JetSingular

/-! The two finite symmetric corrections are forced by the middle block. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

variable {K : Type} [Field K] {D : M K} {S Z : B K}

def baseS (D : M K) := Jet.lyapLeft (D 1 1) (D 2 1)
def baseZ (D : M K) := Jet.lyapRight (D 1 1) (D 1 2)
def canonical (D : M K) := solve D (baseS D) (baseZ D)

theorem canonical_stationary (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0) :
    Stationary D (baseS D) (baseZ D) :=
  ⟨Jet.lyapLeft_sym _ _,Jet.lyapRight_sym _ _,
    Jet.lyapLeft_skew _ _ hd ht,Jet.lyapRight_skew _ _ hd ht⟩

theorem choose_stationary (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0) :
    ∃ S Z, Stationary D S Z := ⟨_,_,canonical_stationary hd ht⟩

theorem canonical_valid (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0) :
    (canonical D).Valid := solve_valid (canonical_stationary hd ht)

variable [CharZero K]

theorem Stationary.unique (s : Stationary D S Z)
    (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0) :
    S=baseS D ∧ Z=baseZ D :=
  ⟨Jet.lyapLeft_unique _ _ _ hd ht s.symS s.first,
    Jet.lyapRight_unique _ _ _ hd ht s.symZ s.second⟩

theorem canonical_finite (s : Shape D) : (canonical D).finite = D :=
  solved s _ _

theorem uniform (s : Shape D) (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0) :
    ∃ p : Plan K, p.Valid ∧ p.finite=D :=
  ⟨canonical D,canonical_valid hd ht,canonical_finite s⟩

end SP03.Series.JetFrame
end
