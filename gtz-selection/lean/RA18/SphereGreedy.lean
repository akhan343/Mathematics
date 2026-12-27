module
public import RA18.SphereMetric
@[expose] public section

/-! A six-score greedy upper bound with a possibly enlarged cap. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

abbrev Scores := Fin 6 → ℝ

def vals (L : Mat) (v : Option Vec) (τ U : ℝ) : Scores :=
  ![L 0 0,L 1 1,L 2 2,if v.isSome then U else τ,τ,τ]

def weighted (g : Scores) (C β : ℝ) := 3*β+C*∑ i, extra (g i) β

def greedy (b : Scores) (C : ℝ) :=
  C*(b 0+b 1+b 2+b 3) +
    if 3 ≤ 5*C then (3-4*C)*b 4 else C*b 4+(3-5*C)*b 5

def Sorted (g b : Scores) := Antitone b ∧ ∃ σ : Equiv.Perm (Fin 6), b = g ∘ σ

lemma weighted_eq (L : Mat) (v : Option Vec) (τ C β : ℝ) :
    maxTotal L v C τ β = weighted (vals L v τ ((v.map (quad L)).getD 0)) C β := by
  cases v <;> simp [maxTotal,tail,weighted,vals,Fin.sum_univ_succ] <;> left <;> ring

lemma sum_scores (g : Scores) : ∑ i, g i = g 0+g 1+g 2+g 3+g 4+g 5 := by
  simp [Fin.sum_univ_succ]
  ring

lemma extra_le {a b : ℝ} (h : a ≤ b) : extra a b=0 := max_eq_right (sub_nonpos.mpr h)
lemma extra_ge {a b : ℝ} (h : b ≤ a) : extra a b=a-b := max_eq_left (sub_nonneg.mpr h)

lemma greedy_weight {b : Scores} (hb : Antitone b) (C : ℝ) :
    ∃ β, weighted b C β=greedy b C := by
  by_cases hc : 3 ≤ 5*C
  · refine ⟨b 4,?_⟩
    rw [greedy,ite_eq_left hc,weighted,sum_scores]
    simp only [extra_ge (hb (show 0 ≤ (4:Fin 6) by decide)),
      extra_ge (hb (show 1 ≤ (4:Fin 6) by decide)),
      extra_ge (hb (show 2 ≤ (4:Fin 6) by decide)),
      extra_ge (hb (show 3 ≤ (4:Fin 6) by decide)),
      extra_le (hb (show 4 ≤ (5:Fin 6) by decide)), extra_le (le_refl (b 4))]
    ring
  refine ⟨b 5,?_⟩
  rw [greedy,ite_eq_right hc,weighted,sum_scores]
  simp only [extra_ge (hb (show 0 ≤ (5:Fin 6) by decide)),
    extra_ge (hb (show 1 ≤ (5:Fin 6) by decide)),
    extra_ge (hb (show 2 ≤ (5:Fin 6) by decide)),
    extra_ge (hb (show 3 ≤ (5:Fin 6) by decide)),
    extra_ge (hb (show 4 ≤ (5:Fin 6) by decide)), extra_le (le_refl (b 5))]
  ring

lemma sorted_weight {g b : Scores} (hb : Sorted g b) (C : ℝ) :
    ∃ β, weighted g C β=greedy b C := by
  obtain ⟨β,he⟩ := greedy_weight hb.1 C
  obtain ⟨σ,hs⟩ := hb.2
  refine ⟨β,?_⟩
  rw [← he,hs,weighted,weighted,← Equiv.sum_comp σ (fun i => extra (g i) β)]
  rfl

variable {L : Mat} {v : Option Vec} {C c τ U : ℝ} {b : Scores}

lemma weighted_mono {f g : Scores} (hf : ∀ i, f i ≤ g i)
    (hc : 0 ≤ c) (hC : c ≤ C) (β : ℝ) : weighted f c β ≤ weighted g C β := by
  unfold weighted
  apply add_le_add le_rfl
  apply mul_le_mul hC _ (sum_nonneg fun i _ => le_max_right _ _) (hc.trans hC)
  exact sum_le_sum fun i _ => max_le_max (sub_le_sub_right (hf i) β) le_rfl

theorem greedy_limit (hu : ∀ u, v=some u → quad L u ≤ U)
    (hb : Sorted (vals L v τ U) b) (hc : 0 ≤ c) (hC : c ≤ C) :
    ∃ β, maxTotal L v c τ β ≤ greedy b C := by
  obtain ⟨β,he⟩ := sorted_weight hb C
  refine ⟨β,?_⟩
  rw [weighted_eq,← he]
  apply weighted_mono _ hc hC
  intro i
  cases v with
  | none => fin_cases i <;> exact le_refl _
  | some u =>
    fin_cases i <;> first | exact le_refl _ | exact hu u rfl

#print axioms greedy_limit
end RA18.Sphere
