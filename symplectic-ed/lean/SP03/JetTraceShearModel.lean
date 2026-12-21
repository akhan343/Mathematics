module
public import SP03.JetTraceShear

/-! Regular two-by-two coefficients for the cubic pole parameter at trace zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

/-- The ordinary right Lyapunov block is z/s. Its left counterpart is S,
and the first skew remainder is s times a. -/
structure RegSolve (P : M K) (S z a : B K) (s : K) : Prop where
  symS : Sᵀ = S
  symZ : zᵀ = z
  skewA : aᵀ = -a
  first : P 2 1 + S * P 1 1 = s • a
  second : (s • P 1 2 + P 1 1 * z)ᵀ = -(s • P 1 2 + P 1 1 * z)

def regO (P : M K) (S z a : B K) : B K :=
  halfNeg (P 2 2 + (P 1 1 - z*a)ᵀ + S * P 1 2)

def regTilt (P : M K) (S z a : B K) (s : K) : M K :=
  let O := regO P S z a
  let U := -(k*P 0 1)
  let B₀ := -(k*P 0 2)
  let C := -(k*P 0 3)
  let L := s • (P 2 3+1+S*P 1 3) - (S*z+S*z)
  let Q := s • P 1 3 - (z+z) - z*(P 2 3+S*P 1 3)
  !![0,0,0,0;
     -(z*Uᵀ)-s • B₀ᵀ,0,0,0;
     (S*z-s • (1:B K))*Uᵀ+s • (S*B₀ᵀ),-(s • (O*U)),-(s • (O*B₀)),-(s • (O*C));
     0,k*(s • (1-Oᵀ*P 1 1)+Lᵀ),k*(Qᵀ-s • (Oᵀ*P 1 2)),
       k*(Oᵀ*(z+z-s • P 1 3))]

def regBend (P : M K) (S z a : B K) (s : K) : M K :=
  let O := regO P S z a
  let U := -(k*P 0 1)
  let B₀ := -(k*P 0 2)
  let C := -(k*P 0 3)
  let W := k*z*S*z
  !![0,0,0,0;0,0,0,0;0,0,0,0;
     k*(Oᵀ*(s • (z*Uᵀ)+s^2 • B₀ᵀ)+s^2 • Cᵀ),-(W*U),-(W*B₀),-(W*C)]

def regInput (P : M K) (S z a : B K) (s : K) : M K :=
  P + s^2 • regTilt P S z a s + s^4 • regBend P S z a s

def regTail (P : M K) (S z a : B K) (s : K) : M K :=
  let O := regO P S z a
  !![0,0,0,0;0,z,s • (1:B K),0;
     s • O,S*z-s • (1:B K),s • S,0;
     s^2 • (k*z*S*z),s^3 • (k*Oᵀ*z),s^4 • (k*Oᵀ),s^4 • k]

end SP03.Series.JetFrame
end
