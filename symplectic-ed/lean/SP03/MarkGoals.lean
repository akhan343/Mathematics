module
public import SP03.MarkTable

/-! Quartic certificates for every term of each original entry. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify

set_option maxRecDepth 16000

def meets (s : Tuple) := (List.range 52).any fun i => decide (lookup tab (goal i)=s)
def covers (r : Row) :=
  r.all fun a => r.all fun b => r.all fun c => r.all fun d =>
    meets (order a.1 b.1 c.1 d.1)

set_option maxHeartbeats 40000000 in
theorem fourth_ok : (List.range 52).all attempt=true := by decide +kernel

theorem cover_ok : (List.range 64).all (fun k => covers (basis k))=true := by decide +kernel

end SP03.Series.Gauge.Plane.Pole.Cut.Verify
