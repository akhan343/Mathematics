module

public import FR11.GeneralMiddle

/-!
# Discrete variance bounds with odd cardinality
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability.Middle

variable {d m : ℕ}

theorem mass {f : Fin d → ℝ} {s : Finset (Fin d)} {a b : ℝ}
    (ht : ∑ i ∈ s, f i = 0) (ha : ∀ i, f i ≤ a) (hb : ∀ i, b ≤ f i) :
    ∃ (p q : ℕ) (T : ℝ), p+q = s.card ∧ T ≤ p*a ∧ T ≤ q*(-b) ∧
      (∑ i ∈ s, f i^2) ≤ (a-b)*T := by
  let P := s.filter (fun i => 0 < f i)
  let Q := s.filter (fun i => ¬0 < f i)
  let T := ∑ i ∈ P, f i
  have hq : ∑ i ∈ Q, f i = -T := by
    exact eq_neg_of_add_eq_zero_right
      ((Finset.sum_filter_add_sum_filter_not s (fun i => 0 < f i) f).trans ht)
  refine ⟨P.card,Q.card,T,Finset.card_filter_add_card_filter_not _,?_,?_,?_⟩
  · simpa using Finset.sum_le_sum (s := P) (fun i _ => ha i)
  · have h := Finset.sum_le_sum (s := Q) (fun i _ => hb i)
    rw [hq,Finset.sum_const,nsmul_eq_mul] at h
    linarith
  · have h1 := Finset.sum_le_sum (s := P) (fun i h =>
      mul_le_mul_of_nonneg_left (ha i) (Finset.mem_filter.mp h).2.le)
    have h2 := Finset.sum_le_sum (s := Q) (fun i h =>
      mul_le_mul_of_nonpos_left (hb i) (not_lt.mp (Finset.mem_filter.mp h).2))
    rw [← Finset.sum_mul] at h1 h2
    rw [hq] at h2
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < f i)]
    change (∑ i ∈ P, f i^2) + (∑ i ∈ Q, f i^2) ≤ _
    simp only [sq]
    unfold T at *
    linarith

theorem variance {f : Fin d → ℝ} {s : Finset (Fin d)} {a b : ℝ}
    (ht : ∑ i ∈ s, f i = 0) (ha : ∀ i, f i ≤ a) (hb : ∀ i, b ≤ f i)
    (he : b ≤ a) (ho : s.card % 2 = 1) :
    4*(∑ i ∈ s, f i^2) ≤ ((s.card:ℝ)-1/s.card)*(a-b)^2 ∧
    (a+b = 0 → 4*(∑ i ∈ s, f i^2) ≤ ((s.card:ℝ)-1)*(a-b)^2) := by
  obtain ⟨p,q,T,hpq,hp,hq,hT⟩ := mass ht ha hb
  have hw : 0 ≤ a-b := sub_nonneg.mpr he
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast (by omega : 0 < s.card)
  have hsum : (p:ℝ)+q = s.card := by exact_mod_cast hpq
  have hdiff : 1 ≤ ((p:ℝ)-q)^2 := by
    rcases lt_or_gt_of_ne (by omega : p ≠ q) with h|h
    · have h1 : (p:ℝ)+1 ≤ q := by exact_mod_cast h
      nlinarith
    · have h1 : (q:ℝ)+1 ≤ p := by exact_mod_cast h
      nlinarith
  have hprod : 4*(p:ℝ)*q ≤ (s.card:ℝ)^2-1 := by
    rw [← hsum]
    nlinarith
  constructor
  · have hu : (s.card:ℝ)*T ≤ p*q*(a-b) := by
      rw [← hsum]
      linear_combination (q:ℝ) * hp + (p:ℝ) * hq
    apply (mul_le_mul_iff_right₀ hn).mp
    field_simp
    linear_combination 4*s.card*hT + 4*(a-b)*hu + (a-b)^2*hprod
  · intro hz
    have hu : 4*T ≤ ((s.card:ℝ)-1)*(a-b) := by
      rcases lt_or_gt_of_ne (by omega : p ≠ q) with h|h
      · have hl : 2*(p:ℝ)+1 ≤ s.card := by exact_mod_cast (by omega : 2*p+1 ≤ s.card)
        linear_combination 4*hp + (a-b)*hl + 2*p*hz
      · have hl : 2*(q:ℝ)+1 ≤ s.card := by exact_mod_cast (by omega : 2*q+1 ≤ s.card)
        linear_combination 4*hq + (a-b)*hl - 2*q*hz
    linear_combination 4*hT + (a-b)*hu

theorem middle_data {d : ℕ} (hd : 3 ≤ d) (ho : d % 2 = 1)
    {f : Fin d → ℝ} (hn : f ≠ 0) {i j : Fin d}
    (ha : ∀ k, f k ≤ f i) (hb : ∀ k, f j ≤ f k)
    (ht : ∑ k, f k = f i + f j) :
    i ≠ j ∧ 0 ≤ f i ∧ f j ≤ 0 ∧ f j < f i ∧
    4*(∑ k, f k^2) ≤ ((d:ℝ)-1/((d:ℝ)-2))*(f i-f j)^2 + 2*(f i+f j)^2 ∧
    (f i+f j=0 → 4*(∑ k, f k^2) ≤ ((d:ℝ)-1)*(f i-f j)^2) := by
  have hg : f j < f i := by
    by_contra! he
    have hc (k : Fin d) : f k = f i := by linarith [ha k,hb k]
    rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hc k),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc j] at ht
    have h0 : (d:ℝ) > 2 := by exact_mod_cast hd
    have h : f i = 0 := by
      apply (mul_eq_zero.mp (show ((d:ℝ)-2)*f i = 0 by linarith)).resolve_left
      linarith
    exact hn (funext fun k => (hc k).trans h)
  have he : i ≠ j := by rintro rfl; exact (lt_irrefl _ hg)
  let s := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm he,Finset.mem_univ _⟩
  have hsum (F : Fin d → ℝ) : ∑ k, F k = (∑ k ∈ s, F k) + F i + F j := by
    unfold s
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj]
    ring
  have hcard : s.card = d-2 := by
    unfold s
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    omega
  have hcast : (s.card:ℝ) = (d:ℝ)-2 := by rw [hcard,Nat.cast_sub (by omega)]; norm_num
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast (by omega : 0 < s.card)
  have hz : ∑ k ∈ s, f k = 0 := by linarith [hsum f]
  have h1 := Finset.sum_le_sum (s := s) (fun k _ => ha k)
  have h2 := Finset.sum_le_sum (s := s) (fun k _ => hb k)
  rw [hz,Finset.sum_const,nsmul_eq_mul] at h1 h2
  obtain ⟨hu,hv⟩ := variance hz ha hb hg.le (by omega)
  rw [hcast] at hu hv
  refine ⟨he,nonneg_of_mul_nonneg_right h1 hp,nonpos_of_mul_nonpos_right h2 hp,hg,?_,?_⟩
  · rw [hsum (fun k => f k^2)]
    linear_combination hu
  · intro h
    rw [hsum (fun k => f k^2)]
    linear_combination hv h + 2*(f i+f j)*h

end FR11.RealStability.Middle
