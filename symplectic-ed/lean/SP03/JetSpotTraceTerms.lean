module
public import SP03.JetSpotMarkMap
public import SP03.JetSpotTransfer
public import SP03.JetFrameTraceTest

/-! Reduction of the normalized tilt and its derivative through a place. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

open JetFrame.TraceFlow
variable {s : Place} {P T V : M ℂ} {D E' W : M K} {q : B ℂ} {v : B K}

theorem Match.t_gap (h : Match s q v) : At s (tGap q) (tGap v) :=
  (h 0 1).sub (h 1 0)

namespace Fits

theorem nil : Fits s 0 0 := fun _ _ => Match.zero

theorem t_left (h : Fits s P D) (t : Fits s T E') :
    At s (tLeft P T) (tLeft D E') := ((h 2 1).mul (t 1 1).adj).t_gap

theorem t_right (h : Fits s P D) (t : Fits s T E') :
    At s (tRight P T) (tRight D E') := ((h 1 1).adj.mul (t 1 2)).t_gap

theorem t_s (h : Fits s P D) (d : (D 1 1).det≠0) :
    Match s (tS P) (tS D) := (h 2 1).neg.mul ((h 1 1).inv d)

theorem t_b (h : Fits s P D) (t : Fits s T E') (e : (E' 1 1).trace≠0) :
    At s (tBeta P T) (tBeta D E') := (h.t_right h).neg.div (t 1 1).trace e

theorem t_z (h : Fits s P D) (t : Fits s T E') (d : (D 1 1).det≠0) (e : (E' 1 1).trace≠0) :
    Match s (tZ P T) (tZ D E') :=
  ((h 1 1).inv d).mul (Match.k.scale (h.t_b t e))

theorem t_a (h : Fits s P D) (t : Fits s T E') (r : Fits s V W) (e : (E' 1 1).trace≠0) :
    Match s (tA P T V) (tA D E' W) :=
  Match.k.scale ((((h.t_left r).add (r.t_left h)).add (t.t_left t)).neg.div (t 1 1).trace e)

theorem t_s' (h : Fits s P D) (t : Fits s T E') (r : Fits s V W)
    (d : (D 1 1).det≠0) (e : (E' 1 1).trace≠0) :
    Match s (tS' P T V) (tS' D E' W) :=
  (((h.t_a t r e).sub (t 2 1)).sub ((h.t_s d).mul (t 1 1))).mul ((h 1 1).inv d)

theorem t_z' (h : Fits s P D) (t : Fits s T E') (r : Fits s V W)
    (d : (D 1 1).det≠0) (e : (E' 1 1).trace≠0) :
    Match s (tZ' P T V) (tZ' D E' W) := by
  have l := (((t.t_right h).add (h.t_right t)).neg.sub
    ((h.t_b t e).mul (r 1 1).trace)).div (t 1 1).trace e
  exact ((h 1 1).inv d).mul (((Match.k.scale l).sub (h 1 2)).sub ((t 1 1).mul (h.t_z t d e)))

#print axioms t_z'
end Fits
end SP03.Series.JetSpot
end
