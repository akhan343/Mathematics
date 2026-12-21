module
public import SP03.JetTraceDefs
public import SP03.JetFrameSpin

/-! The normalized regular tilt at a simple trace zero, including its first derivative. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

def normTilt (P : M K) (S z a : B K) (s : K) : M K :=
  let O := regO P S z a
  let U := -(k*P 0 1)
  let B₀ := -(k*P 0 2)
  let C := -(k*P 0 3)
  let L := s • (P 2 3+1+S*P 1 3) - (S*z+S*z)
  let Q := s • P 1 3 - (z+z) - z*(P 2 3+S*P 1 3)
  !![0,0,0,0;
     -(z*Uᵀ)-s • B₀ᵀ,0,0,0;
     (S*z-s • (1:B K))*Uᵀ+s • (S*B₀ᵀ),-(s • (O*U)),-(s • (O*B₀)),-(s • (O*C));
     0,k*(s • (1-Oᵀ*P 1 1)+Lᵀ),k*(Qᵀ-s • (Oᵀ*P 1 2)),0]

def traceL (P : M K) (q : B K) : M K :=
  normTilt P (tS P) (tZ P (spinDir P q)) 0 0

def slopeTilt (P T : M K) (S z a S₁ z₁ : B K) : M K :=
  let O := regO P S z a
  let U := -(k*P 0 1)
  let U₁ := -(k*T 0 1)
  let B₀ := -(k*P 0 2)
  let C := -(k*P 0 3)
  let H := S₁*z + S*z₁
  let L := (P 2 3+1+S*P 1 3) - (H+H)
  let Q := P 1 3 - (z₁+z₁) - (z₁*(P 2 3+S*P 1 3)+z*(T 2 3+(S₁*P 1 3+S*T 1 3)))
  !![0,0,0,0;
     -(z₁*Uᵀ+z*U₁ᵀ)-B₀ᵀ,0,0,0;
     ((H-1)*Uᵀ+S*z*U₁ᵀ)+S*B₀ᵀ,-(O*U),-(O*B₀),-(O*C);
     0,k*((1-Oᵀ*P 1 1)+Lᵀ),k*(Qᵀ-Oᵀ*P 1 2),0]

def traceK (P : M K) (q : B K) (V : M K) : M K :=
  let T := spinDir P q
  slopeTilt P T (tS P) (tZ P T) (tA P T V) (tS' P T V) (tZ' P T V)

def traceN (P : M K) (q : B K) (V : M K) : M K := traceK P q V - traceK P q 0

theorem traceL_30 (P : M K) (q : B K) : traceL P q 3 0 = 0 := rfl
theorem traceK_30 (P : M K) (q : B K) (V : M K) : traceK P q V 3 0 = 0 := rfl

end SP03.Series.JetFrame
end
