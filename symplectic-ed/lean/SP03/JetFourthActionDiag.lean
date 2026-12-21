module
public import SP03.JetFrameCurveSolve

/-! A block diagonal change of isotropic coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2800000

def diagLift (H : B F) : M F :=
  !![Hᵀ,0,0,0;0,1,0,0;0,0,1,0;0,0,0,H⁻¹]

end SP03.Series.JetFrame
end
