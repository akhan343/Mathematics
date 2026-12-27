module
public import RA18.SphereInteger
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

/-! Dyadic upper bounds for the six weighted scores. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

abbrev Array6 := Fin 6 → ℤ

def sumZ (b : Array6) := b 0+b 1+b 2+b 3+b 4+b 5
def upperZ (g : Array6) (C β : ℤ) :=
  3*β*Q+C*sumZ (fun i => max (g i-β) 0)
def capOK (g : Array6) (C lb : ℤ) :=
  (List.finRange 6).any fun i => decide (upperZ g C (g i) < lb*Q)

lemma val_extra (a b : ℤ) : extra (val a) (val b) = val (max (a-b) 0) := by
  rw [extra,val_max,val_zero,sub_eq_add_neg a,val_add,val_neg,sub_eq_add_neg]

lemma val_sum (g : Array6) : ∑ i, val (g i) = val (sumZ g) := by
  rw [sum_scores]
  simp only [sumZ,val_add]

lemma weightedZ (g : Array6) (C β : ℤ) :
    weighted (val ∘ g) (val C) (val β) * ((Q:ℝ)*Q) = upperZ g C β := by
  unfold weighted upperZ
  simp only [Function.comp_apply,val_extra]
  rw [val_sum]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,val]
  have hq := QR
  field_simp

lemma capOK_weight {g : Array6} {C lb : ℤ} (h : capOK g C lb=true) :
    ∃ β, weighted (val ∘ g) (val C) β < val lb := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  have hu : upperZ g C (g i) < lb*Q := of_decide_eq_true hi
  refine ⟨val (g i),?_⟩
  rw [← mul_lt_mul_iff_left₀ (mul_pos QR QR),weightedZ]
  have he : val lb*((Q:ℝ)*Q) = ↑(lb*Q) := by
    rw [val,← mul_assoc,div_mul_cancel₀ _ QR.ne',Int.cast_mul]
  rw [he]
  exact_mod_cast hu

lemma greedy_le {C : ℝ} (hc : 1/2 ≤ C) (hC : C ≤ 3/4) (g : Scores) (β : ℝ) :
    greedy g C ≤ weighted g C β := by
  have hc0 : 0 ≤ C := by linarith
  have ha (i) : C*g i ≤ C*β+C*extra (g i) β := clip hc0 le_rfl le_rfl _
  rw [greedy,weighted,sum_scores]
  split
  · have h4 := clip (show 0 ≤ 3-4*C by linarith) (show 3-4*C ≤ C by linarith)
      (le_refl (g 4)) β
    have h5 := clip (show (0:ℝ) ≤ 0 by norm_num) hc0 (le_refl (g 5)) β
    linarith only [ha 0,ha 1,ha 2,ha 3,h4,h5]
  have h5 := clip (show 0 ≤ 3-5*C by linarith) (show 3-5*C ≤ C by linarith)
    (le_refl (g 5)) β
  linarith only [ha 0,ha 1,ha 2,ha 3,ha 4,h5]

theorem capOK_sound {g : Array6} {C lb : ℤ} (h : capOK g C lb=true)
    (hc : 1/2 ≤ val C) (hC : val C ≤ 3/4) :
    ∃ b, Sorted (val ∘ g) b ∧ greedy b (val C) < val lb := by
  obtain ⟨β,hβ⟩ := capOK_weight h
  let f := val ∘ g
  let σ := Tuple.sortDesc f
  refine ⟨f ∘ σ,⟨Tuple.antitone_sortDesc f,σ,rfl⟩,(greedy_le hc hC _ β).trans_lt ?_⟩
  change weighted f (val C) β < _ at hβ
  rw [weighted,← Equiv.sum_comp σ (fun i => extra (f i) β)] at hβ
  exact hβ

#print axioms capOK_sound
end RA18.Sphere.Fixed
