module
public import SP03.MergeExtract
public import SP03.MergeThree
public import SP03.MergeFour

/-! Checked integer values of the two merged sums and the induced arithmetic prediction. No geometric hypothesis is used for the digits. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


theorem digits : clean 3 ∧ clean 4 ∧ digit 3=1056 ∧ digit 4=radix-3984 :=
  ⟨check3.1,check4.1,check3.2,check4.2⟩

def combination : ℤ := (4*(digit 3:ℤ) - (digit 4:ℤ)) % (radix:ℤ)

theorem merged_value : combination = 8208 := by
  rw [combination,check3.2,check4.2]; decide

def arithmeticDegree : ℤ := 23184 + combination
def arithmeticOdd : ℤ := (arithmeticDegree - 2176)/2

theorem computed : arithmeticDegree = 31392 ∧ arithmeticOdd = 14608 := by
  unfold arithmeticOdd arithmeticDegree
  rw [merged_value]; decide

noncomputable section
theorem coefficient_three {b : ℤ} (e : Leading (Form.function 3) (exponent 3) b) :
    b ≡ 1056 [ZMOD (radix:ℤ)] := by
  have h := extract e (by decide) check3.1
  rw [check3.2] at h
  exact h

theorem coefficient_four {b : ℤ} (e : Leading (Form.function 4) (exponent 4) b) :
    b ≡ -3984 [ZMOD (radix:ℤ)] := by
  have h := extract e (by decide) check4.1
  rw [check4.2] at h
  exact h.trans (by decide)

end

end SP03.Merge
