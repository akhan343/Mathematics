module
public import FR11.TernaryData
@[expose] public section
noncomputable section
namespace FR11.Rotation.Example

theorem bounded : ∀ i j k, data i j k ∈ ({-1,0,1} : Finset ℤ) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem data_eq (i j : Fin 7) :
    F (Pi.single i 1) (Pi.single j 1) = fun k => ((data i j k : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [F,pack,a,b,c,data,Pi.single_apply] <;>
    funext k <;> fin_cases k <;> norm_num

theorem coefficients (k : Fin 12) (i j : Fin 7) :
    family k i j = (data i j k : ℝ) := congrFun (data_eq i j) k

#print axioms bounded
#print axioms coefficients
#print axioms retrieves

end FR11.Rotation.Example
