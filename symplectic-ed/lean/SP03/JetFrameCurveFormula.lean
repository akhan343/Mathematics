module
public import SP03.JetFrameLyapBasic

/-! The differential of the first velocity in finite block coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

def derivS (D T : M K) : B K := Jet.lyapLeft (D 1 1) (T 2 1 + baseS D * T 1 1)
def derivZ (D T : M K) : B K := Jet.lyapRight (D 1 1) (T 1 2 + T 1 1 * baseZ D)

def derivPlan (D T : M K) : Plan K :=
  let p := canonical D
  let S := derivS D T
  let Z := derivZ D T
  let A := T 2 1 + (S * D 1 1 + p.S * T 1 1)
  let N := (T 1 1 - (Z * p.A + p.Z * A))ᵀ
  let H := T 1 2 + (Z * p.N + p.Z * N)
  let O := halfNeg (T 2 2 + N + (S * D 1 2 + p.S * T 1 2))
  let P := T 2 3 - (S * p.Z + p.S * Z) + (S * (D 1 3 - p.Z) + p.S * (T 1 3 - Z))
  ⟨-(k*T 0 1),-(k*T 0 2),-(k*T 0 3),A,N,P,H,T 1 3 - Z - (Z * p.P + p.Z * P),O,S,Z⟩

def Plan.dlin (p t : Plan K) : M K :=
  !![0,0,0,0;
     -(t.Z*p.Uᵀ + p.Z*t.Uᵀ) - t.B₀ᵀ,0,0,0;
     ((t.S*p.Z + p.S*t.Z)*p.Uᵀ + (p.S*p.Z-1)*t.Uᵀ) + (t.S*p.B₀ᵀ + p.S*t.B₀ᵀ),
       -(t.O*p.U + p.O*t.U),-(t.O*p.B₀ + p.O*t.B₀),-(t.O*p.C + p.O*t.C);
     0,k*(-(t.Oᵀ*(p.Z*p.A+p.Nᵀ) + p.Oᵀ*((t.Z*p.A+p.Z*t.A)+t.Nᵀ)) + t.Pᵀ),
       k*(t.Qᵀ - (t.Oᵀ*(p.H-p.Z*p.N) + p.Oᵀ*(t.H-(t.Z*p.N+p.Z*t.N)))),
       k*(t.Oᵀ*(p.Z-p.Z*p.P-p.Q) + p.Oᵀ*(t.Z-(t.Z*p.P+p.Z*t.P)-t.Q))]

def linearDeriv (D T : M K) : M K := (canonical D).dlin (derivPlan D T)

theorem linearDeriv_30 (D T : M K) : linearDeriv D T 3 0 = 0 := rfl

end SP03.Series.JetFrame
end
