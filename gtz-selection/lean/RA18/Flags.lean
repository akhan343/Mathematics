module
public import RA18.LongSupport
@[expose] public section

/-! A symmetric family of Gram vectors indexed by subsets gives
nonnegative binomial moments. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags

variable {τ Ω : Type} [DecidableEq τ] [Fintype Ω]

def bracket (p f g : Ω → ℝ) : ℝ := ∑ x, p x * (f x * g x)

theorem bracket_symm (p f g : Ω → ℝ) : bracket p f g = bracket p g f := by
  simp only [bracket,mul_comm (f _) (g _)]

private lemma bracket_diff (p f g f' g' : Ω → ℝ) :
    bracket p (f - f') (g - g') =
      bracket p f g - bracket p f g' - bracket p f' g + bracket p f' g' := by
  simp only [bracket,Pi.sub_apply,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def score (n : ℕ) (q c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), q i * n.choose i * c i

def lift (q : ℕ → ℝ) (i : ℕ) : ℝ := q i + q (i+1)

private lemma score_split (n : ℕ) (q c : ℕ → ℝ) :
    score (n+1) q c = score n q (fun j => c j - c (j+1)) +
      score n (lift q) (fun j => c (j+1)) := by
  have h := sum_range_succ' (fun i => q i * ((n+1).choose i : ℝ) * c i) (n+1)
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.cast_add,Nat.cast_one,mul_one] at h
  rw [score,h]
  simp only [score,lift,add_mul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [sum_range_succ (fun i => q i * (n.choose i : ℝ) * c i),
    sum_range_succ (fun i => q (i+1) * (n.choose (i+1) : ℝ) * c (i+1))]
  rw [Nat.choose_eq_zero_of_lt (by omega : n < n+1),Nat.cast_zero,mul_zero,zero_mul,add_zero]
  have ht := sum_range_succ' (fun i => q i * (n.choose i : ℝ) * c i) n
  rw [sum_range_succ] at ht
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one] at ht
  linarith

private lemma score_lift (n : ℕ) (q : ℕ → ℝ) :
    score n (lift q) (fun _ => 1) = score (n+1) q (fun _ => 1) := by
  rw [score_split]
  simp [score]

/-- An exchangeable table of inner products indexed by unions
has every positivity property of a mixture of hypergeometric laws. -/
theorem nonneg (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (S : Finset τ)
    (f : Finset τ → Ω → ℝ) (c q : ℕ → ℝ)
    (hf : ∀ I ⊆ S, ∀ J ⊆ S, bracket p (f I) (f J) = c (I ∪ J).card)
    (hq : ∀ k ≤ S.card, 0 ≤ score k q (fun _ => 1)) :
    0 ≤ score S.card q c := by
  induction S using Finset.induction_on generalizing f c q with
  | empty =>
    have hc : 0 ≤ c 0 := by
      have h := hf ∅ (Subset.refl _) ∅ (Subset.refl _)
      simp only [empty_union,card_empty] at h
      rw [← h]
      exact sum_nonneg fun i _ => mul_nonneg (hp i) (mul_self_nonneg _)
    have hz := hq 0 (Nat.zero_le _)
    simp [score] at hz ⊢
    exact mul_nonneg hz hc
  | @insert i S hi ih =>
    have hsub (I : Finset τ) (hI : I ⊆ S) : insert i I ⊆ insert i S :=
      insert_subset_insert i hI
    have hcard (I J : Finset τ) (hI : I ⊆ S) (hJ : J ⊆ S) :
        (insert i (I ∪ J)).card = (I ∪ J).card + 1 :=
      card_insert_of_notMem fun he => hi ((union_subset hI hJ) he)
    rw [card_insert_of_notMem hi] at hq ⊢
    rw [score_split]
    apply add_nonneg
    · refine ih (fun I => f I - f (insert i I)) _ _ ?_
        (fun k hk => hq k (by omega))
      intro I hI J hJ
      rw [bracket_diff,hf I (hI.trans (subset_insert i _)) J (hJ.trans (subset_insert i _)),
        hf I (hI.trans (subset_insert i _)) _ (hsub J hJ),
        hf _ (hsub I hI) J (hJ.trans (subset_insert i _)),
        hf _ (hsub I hI) _ (hsub J hJ)]
      simp only [union_insert,insert_union,insert_idem,hcard I J hI hJ]
      ring
    · refine ih (fun I => f (insert i I)) _ _ ?_ ?_
      · intro I hI J hJ
        rw [hf _ (hsub I hI) _ (hsub J hJ)]
        simp only [union_insert,insert_union,insert_idem,hcard I J hI hJ]
      · intro k hk
        rw [score_lift]
        exact hq _ (by omega)

#print axioms nonneg
end RA18.Volume.Flags
