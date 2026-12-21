import SP03.CutVerified

/-! Negative control. The genuine target is nonzero as a formal row.
Increase its coefficient by one, leaving the witness untouched. -/
open SP03.Series.Gauge.Plane.Pole.Cut.Verify
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

theorem rejects_changed_coefficient :
    test 946 (plus (encode [(goal 0,2)]) (combine table (combo 0))) = false := by
  decide +kernel

theorem rejects_carry : test 1 (1009,base) = false := by decide +kernel

#print axioms rejects_changed_coefficient
#print axioms rejects_carry

