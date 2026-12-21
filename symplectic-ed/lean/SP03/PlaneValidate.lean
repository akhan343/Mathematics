module
public import SP03.PlaneResidue

/-! Nonvanishing tests, support and separation of the tabulated centers. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
set_option Elab.async false

def data2 : Idx 2 → Fp := Sum.elim ![32,13] ![6,34]
def data3 : Idx 3 → Fp := Sum.elim ![34,49,37] ![8,48,39]
theorem diag2_eq : diag2=algebraMap Fp Quad ∘ data2 := by
  funext i; rcases i with i|i <;> fin_cases i <;> decide +kernel
theorem diag3_eq : diag3=algebraMap Fp Quad ∘ data3 := by
  funext i; rcases i with i|i <;> fin_cases i <;> decide +kernel

theorem valid2 (i : Fin 12) : valid (table2 i)=true :=
  testFin_ok (f:=fun j => valid (table2 j)) (by decide +kernel) i
theorem valid3 (i : Fin 80) : valid (table3 i)=true :=
  testFin_ok (f:=fun j => valid (table3 j)) (by decide +kernel) i
theorem separated2 : Function.Injective (fun i => Z (table2 i)) :=
  distinct_ok (by decide +kernel : distinct table2=true)
theorem separated3 : Function.Injective (fun i => Z (table3 i)) :=
  distinct_ok (by decide +kernel : distinct table3=true)

end SP03.Series.Gauge.Plane
end

