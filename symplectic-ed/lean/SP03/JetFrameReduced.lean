module
public import SP03.JetFrameBase

/-! Radical-free block formula, with explicit coefficient field and choice
of the square root of −1. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix

def reduced {K : Type} [Field K] (i : K) (P A : Matrix (Fin 4) (Fin 4) K)
    (U V : Matrix (Fin 4) (Fin 2) K) (S : B K) : M K :=
  let F := Uᵀ*P*U
  let T := Uᵀ*A*U
  let H := Uᵀ*P*V
  let J := Uᵀ*A*V
  let L := Vᵀ*P*V
  let W := Vᵀ*A*V
  !![0,(-i/2) • (Jᵀ-Hᵀ*S*T),-(L-Hᵀ*S*H),(-i/2) • (W-Hᵀ*S*J);
     -(1+1),i • (S*T),(2:K) • (S*H),i • (S*J);
     0,(-1/2:K) • F,0,(-1/2:K) • H;
     0,0,0,1]

end SP03.Series.JetFrame
end
