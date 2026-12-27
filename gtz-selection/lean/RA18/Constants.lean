module
public import RA18.Higher
public import RA18.FourFifths
@[expose] public section

/-! Propagation of the four-fifths weighted estimate by Petkov's
rank recurrence. The constants are upper bounds for real inverse
spectral norms divided by the square root of the number of rows. -/

namespace RA18.Constants
open Higher

theorem three : Both 3 0.8 := start four_fifths (by norm_num)

theorem four : Both 4 0.5619729 :=
  three.next (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Criterion,count,Nat.choose])

theorem five : Both 5 0.3722734 :=
  four.next (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Criterion,count,Nat.choose])

theorem six : Both 6 0.2368035 :=
  five.next (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Criterion,count,Nat.choose])

theorem coefficients :
    Coefficient 3 1.118034 ∧ Coefficient 4 1.333959 ∧
    Coefficient 5 1.638963 ∧ Coefficient 6 2.054973 :=
  ⟨three.coefficient (by norm_num) _ (by norm_num),
   four.coefficient (by norm_num) _ (by norm_num),
   five.coefficient (by norm_num) _ (by norm_num),
   six.coefficient (by norm_num) _ (by norm_num)⟩

#print axioms three
#print axioms four
#print axioms five
#print axioms six
#print axioms coefficients

end RA18.Constants
