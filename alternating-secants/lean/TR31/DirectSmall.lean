module
public import TR31.Propagation
public import TR31.LayerCheck
import Mathlib.Tactic.IntervalCases
import TR31.Direct.P4N9
import TR31.Direct.P4N10
import TR31.Direct.P4N11
import TR31.Direct.P4N12
import TR31.Direct.P4N13
import TR31.Direct.P4N14
import TR31.Direct.P4N15
import TR31.Direct.P4N16
import TR31.Direct.P4N17
import TR31.Direct.P4N18
import TR31.Direct.P4N19
import TR31.Direct.P4N20
import TR31.Direct.P4N21
import TR31.Direct.P5N10
import TR31.Direct.P5N11
import TR31.Direct.P5N12
import TR31.Direct.P5N13
import TR31.Direct.P5N14
import TR31.Direct.P5N15
import TR31.Direct.P5N16
import TR31.Direct.P6N12
import TR31.Direct.P6N13
import TR31.Direct.P6N14
import TR31.Direct.P6N15
import TR31.Direct.P7N14

/-! The ordinary supplement for orders below 6,000. -/

@[expose] public section
namespace TR31.Direct
def limit (p : ℕ) : ℕ :=
  if p = 4 then 26 else if p = 5 then 20 else if p = 6 then 18 else 17

end TR31.Direct
namespace TR31.DirectSmall
open Direct

theorem standard (p N s : ℕ) (hp : 4 ≤ p) (hp' : p ≤ 8)
    (hn : 2*p ≤ N) (hn' : 9 ≤ N) (h : N ≤ limit p) (hm : N.choose p < 6000)
    : secantDim p N s = expectedDim p N s := by
  rw [← Layered.fast_eq] at hm
  interval_cases p <;> norm_num [limit] at h hn
  · interval_cases N
    · exact P4N9.valid s
    · exact P4N10.valid s
    · exact P4N11.valid s
    · exact P4N12.valid s
    · exact P4N13.valid s
    · exact P4N14.valid s
    · exact P4N15.valid s
    · exact P4N16.valid s
    · exact P4N17.valid s
    · exact P4N18.valid s
    · exact P4N19.valid s
    · exact P4N20.valid s
    · exact P4N21.valid s
    · exact False.elim ((by decide : ¬ Layered.fast 22 4 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 23 4 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 24 4 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 25 4 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 26 4 < 6000) hm)
  · interval_cases N
    · exact P5N10.valid s
    · exact P5N11.valid s
    · exact P5N12.valid s
    · exact P5N13.valid s
    · exact P5N14.valid s
    · exact P5N15.valid s
    · exact P5N16.valid s
    · exact False.elim ((by decide : ¬ Layered.fast 17 5 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 18 5 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 19 5 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 20 5 < 6000) hm)
  · interval_cases N
    · exact P6N12.valid s
    · exact P6N13.valid s
    · exact P6N14.valid s
    · exact P6N15.valid s
    · exact False.elim ((by decide : ¬ Layered.fast 16 6 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 17 6 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 18 6 < 6000) hm)
  · interval_cases N
    · exact P7N14.valid s
    · exact False.elim ((by decide : ¬ Layered.fast 15 7 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 16 7 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 17 7 < 6000) hm)
  · interval_cases N
    · exact False.elim ((by decide : ¬ Layered.fast 16 8 < 6000) hm)
    · exact False.elim ((by decide : ¬ Layered.fast 17 8 < 6000) hm)

#print axioms standard
end TR31.DirectSmall
