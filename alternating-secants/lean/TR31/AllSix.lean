module
public import TR31.Multiple
public import TR31.SixA10_0
public import TR31.SixA10_1
public import TR31.SixA11_0
public import TR31.SixA11_1
public import TR31.SixA7_0
public import TR31.SixA7_1
public import TR31.SixA8_0
public import TR31.SixA8_1
public import TR31.SixA9_0
public import TR31.SixA9_1
public import TR31.SixB3_0
public import TR31.SixB3_1
public import TR31.SixB4_0
public import TR31.SixB4_1
public import TR31.SixB5_0
public import TR31.SixB5_1
public import TR31.SixB7_0
public import TR31.SixB7_1
public import TR31.SixB8_0
public import TR31.SixB8_1
public import TR31.SixC1_0
public import TR31.SixC1_1
public import TR31.SixC2_0
public import TR31.SixC2_1
public import TR31.SixC3_0
public import TR31.SixC3_1
public import TR31.SixC4_0
public import TR31.SixC4_1
public import TR31.SixC5_0
public import TR31.SixC5_1

@[expose] public section
namespace TR31.Six

theorem seeds : Seeds where
  ordinary n hn hn' hi := by
    interval_cases n <;> cases hi <;>
      norm_num [A,goal,threshold,show Nat.choose 6 3 = 20 by decide,
        show Nat.choose 7 3 = 35 by decide,show Nat.choose 8 3 = 56 by decide,
        show Nat.choose 9 3 = 84 by decide,show Nat.choose 10 3 = 120 by decide,
        show Nat.choose 11 3 = 165 by decide] <;>
      first | exact A.seed | exact A7_0.seed | exact A7_1.seed | exact A8_0.seed |
        exact A8_1.seed | exact A9_0.seed | exact A9_1.seed | exact A10_0.seed |
        exact A10_1.seed | exact A11_0.seed | exact A11_1.seed
  one m hm hm' hi := by
    interval_cases m <;> cases hi <;>
      norm_num [B,first,threshold,inc] <;>
      first | exact B0.seed | exact B1.seed | exact B3_0.seed | exact B3_1.seed |
        exact B4_0.seed | exact B4_1.seed | exact B5_0.seed | exact B5_1.seed |
        exact B7_0.seed | exact B7_1.seed | exact B8_0.seed | exact B8_1.seed
  two m hm hi := by
    interval_cases m <;> cases hi <;>
      norm_num [C,second,inc] <;>
      first | exact C0.seed | exact C1.seed | exact C1_0.seed | exact C1_1.seed |
        exact C2_0.seed | exact C2_1.seed | exact C3_0.seed | exact C3_1.seed |
        exact C4_0.seed | exact C4_1.seed | exact C5_0.seed | exact C5_1.seed
  three := D.seed

/-- Unconditional degree-three theorem, retaining a rank interval at each N. -/
theorem range (n s : ℕ) (hn : 6 ≤ n)
    (hs : s ≤ threshold n false ∨ threshold n true ≤ s) :
    secantDim 3 n s = expectedDim 3 n s :=
  endpoint hn (seeds.all_ordinary n hn false) (seeds.all_ordinary n hn true) s hs

end TR31.Six
