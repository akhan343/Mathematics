module
public import SP03.TriangleDirection

/-! The witness also kills the homogeneous part of the first neutral conic. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


namespace Sym
variable {p : Param ℂ}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem isotropic_direction (w : p.reg) :
    quad cfg.chart (cfg.data p.diag p.factors) 0 (direction p) 0=0 := by
  obtain ⟨u,v,x,y,z,d⟩ := w
  simp [quad,neutral,diagTerm,sqTerm,squares,cfg,Config.chart,Config.data,Config.which,
    coeff,sum_col,Param.factors,Param.diag,ix,direction,head,ten,six,three,
    fourTab,l,r,bb,show (1:E)+1=2 by decide,show (1:E)+2=0 by decide,
    show (2:E)+1=0 by decide,show (2:E)+2=1 by decide]
  field_simp
  ring
end Sym

end SP03.Triple.Triangle
