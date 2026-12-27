import Transfer.Recursion
open MF25.QE
-- The first six values here use proved base cases.
#guard (List.range 6).map recurrence == [1,2,4,8,12,20]
#eval (List.range 6).map recurrence
#eval (List.range 9).map (fun k => cap (k+7))
