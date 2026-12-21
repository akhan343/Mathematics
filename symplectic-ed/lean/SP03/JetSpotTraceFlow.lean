module
public import SP03.JetSpotTraceReg

/-! Reduction of the angular and radial trace obstructions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

open JetFrame.TraceFlow
variable {s : Place} {P T V : M ℂ} {D E' W : M K} {q : B ℂ} {v : B K}

namespace Fits
variable {A B₂ L U : M ℂ} {A' B' L' U' : M K}

theorem t_left_block (h : Fits s P D) (m : Match s q v) (y : Fits s T E') :
    Fits s (left P q T) (left D v E') := by
  have f := (m.mul (y 2 0)).neg
  have k := (At.two s).inv (by decide +kernel)
  exact Fits.spinA ((y 3 3).sub (((y 3 1).mul m).mul (h 2 3))).tr
    (((y 0 0).add ((h 0 1).mul f)).scale k) ((y 3 1).mul m).tr
    (((y 1 0).add ((h 1 1).mul f)).scale k)

theorem t_right_block (m : Match s q v) (y : Fits s T E') :
    Fits s (right q T) (right v E') :=
  Fits.spinB (m.mul (y 2 0)).neg Match.zero

theorem t_stretch (m : Match s q v) (y : Fits s T E') :
    Match s (stretch q T) (stretch v E') :=
  ((y 3 2).neg.add (m.mul (y 2 0)).neg.tr).mul Match.k

theorem t_adj (h : Fits s P D) (m : Match s q v) (y : Fits s T E') :
    Fits s (adj P q T) (adj D v E') :=
  ((y.neg.sub ((h.t_left_block m y).mul h)).sub (h.mul (t_right_block m y))).sub
    ((Fits.markC (t_stretch m y)).mul Fits.markW)

theorem t_lift (h : Fits s P D) (m : Match s q v) (y : Fits s T E') :
    Fits s (lift P q T) (lift D v E') :=
  ((h.t_adj m y).add y).add ((Fits.markC (t_stretch m y)).mul Fits.markW)

theorem t_tau (h : Fits s P D) (m : Match s q v) (y : Fits s T E') :
    At s (tau P q T) (tau D v E') :=
  ((y 3 2).add (m.mul ((y 2 0).sub ((h 2 3).mul (y 3 0))))).trace

theorem t_e (h : Fits s P D) (m : Match s q v) :
    Fits s (TraceFlow.E P q) (TraceFlow.E D v) := by
  have t := h.spin_dir m
  exact (((h.spin_left m).mul t).add (t.mul Fits.spin_right)).scale (At.one s).half

theorem t_drift (h : Fits s P D) (m : Match s q v)
    (d : (D 1 1).det≠0) (e : (spinDir D v 1 1).trace≠0) :
    Fits s (drift P q) (drift D v) := by
  have t := h.spin_dir m
  have l := h.t_l m d e
  have z := h.t_lift m l
  exact (((((h.spin_left m).mul z).add (z.mul Fits.spin_right)).add
    ((h.t_left_block m l).mul t)).add (t.mul (t_right_block m l))).scale (At.one s).half

theorem t_lin (h : Fits s P D) (m : Match s q v)
    (d : (D 1 1).det≠0) (e : (spinDir D v 1 1).trace≠0) :
    At s (lin P q) (lin D v) :=
  h.t_tau m ((h.t_drift m d e).add (h.t_k m (h.t_adj m (h.t_e m)) d e))

theorem t_n (h : Fits s P D) (m : Match s q v)
    (d : (D 1 1).det≠0) (e : (spinDir D v 1 1).trace≠0) :
    Fits s (TraceFlow.N P q) (TraceFlow.N D v) :=
  (h.t_k m (h.t_adj m (h.t_l m d e)) d e).sub (h.t_k m Fits.nil d e)

theorem t_quad (h : Fits s P D) (m : Match s q v)
    (d : (D 1 1).det≠0) (e : (spinDir D v 1 1).trace≠0) :
    At s (quad P q) (quad D v) := h.t_tau m (h.t_n m d e)

theorem t_extra (a : Fits s A A') (b : Fits s B₂ B') (l : Fits s L L') (u : Fits s U U')
    (t : Fits s T E') (r : Fits s P D) (w : Fits s V W) :
    Fits s (extra4 A B₂ L U 0 0 T P V) (extra4 A' B' L' U' 0 0 E' D W) := by
  have z : At s (1/4) (1/4) := by
    have j : At s 4 4 := by simpa using At.nat s 4
    exact (At.one s).div j (by decide +kernel)
  have x := ((((a.mul w).add (w.mul b)).add (l.mul r)).add (r.mul u))
  have y := ((x.add (Fits.nil.mul t)).add (t.mul Fits.nil)).scale (At.one s).half
  exact y.add (((((a.mul t).mul u).add ((l.mul t).mul b)).add ((a.mul r).mul b)).scale z)

theorem t_radial (h : Fits s P D) (m : Match s q v)
    (d : (D 1 1).det≠0) (e : (spinDir D v 1 1).trace≠0) (q₀ : quad D v ≠ 0) :
    At s (radial P q) (radial D v) := by
  have t := h.spin_dir m
  have r : At s (TraceFlow.rate P q) (TraceFlow.rate D v) :=
    (h.t_lin m d e).neg.div (h.t_quad m d e) q₀
  have E₀ := h.t_e m
  have L₀ := h.t_l m d e
  have x := (h.t_left_block m E₀).add ((h.t_left_block m L₀).scale r)
  have y := (t_right_block m E₀).add ((t_right_block m L₀).scale r)
  have g := (h.t_adj m E₀).add ((Fits.markC (t_stretch m E₀)).mul Fits.markW)
  have i := g.add ((h.t_lift m L₀).scale r)
  have j := ((h.t_k m (h.t_adj m E₀) d e).add ((h.t_n m d e).scale r)).scale r
  exact ((t_extra (h.spin_left m) Fits.spin_right x y t i j) 3 0).t_gap

#print axioms t_radial
end Fits

end SP03.Series.JetSpot
end
