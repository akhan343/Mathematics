module
public import SP03.JetFrameCurveFormula

/-! First variations of the quadratic and constant terms in a marked shell. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

def Plan.dquad (p t : Plan K) : M K :=
  !![0,0,0,0;0,0,0,0;0,0,0,0;
     k*((t.Oᵀ*(p.Z*p.Uᵀ+p.B₀ᵀ)+p.Oᵀ*((t.Z*p.Uᵀ+p.Z*t.Uᵀ)+t.B₀ᵀ))+t.Cᵀ),0,0,0]

def Plan.dmiddle (p t : Plan K) : M K :=
  !![0,0,0,0;0,t.Z,0,0;t.O,t.S*p.Z+p.S*t.Z,t.S,0;0,0,0,0]

def quadDeriv (P T : M K) : M K := (canonical P).dquad (derivPlan P T)
def middleDeriv (P T : M K) : M K := (canonical P).dmiddle (derivPlan P T)

theorem middleDeriv_row (P T : M K) (i : Fin 4) : middleDeriv P T 0 i = 0 := by
  fin_cases i <;> rfl

end SP03.Series.JetFrame
end
