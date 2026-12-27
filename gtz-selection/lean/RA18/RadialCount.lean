module
public import RA18.RadialLocal
@[expose] public section
/-! Radial sums on the graph of single exchanges, and a lower recurrence. -/
open Matrix Finset
noncomputable section
namespace RA18.Radial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

private def edges (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Finset (Σ _ : Finset ι, ι × ι) :=
  (powersetCard r univ).sigma fun S => (univ \ S) ×ˢ S

private def rev (p : Σ _ : Finset ι, ι × ι) : Σ _ : Finset ι, ι × ι :=
  ⟨move p.1 p.2.2 p.2.1, p.2.swap⟩

private lemma edge_mem (S : Finset ι) (j i : ι) :
    (⟨S,j,i⟩ : Σ _ : Finset ι, ι × ι) ∈ edges ι r ↔
        S.card = r ∧ j ∉ S ∧ i ∈ S := by
  simp [edges,mem_powersetCard]

private lemma rev_mem (p) (hp : p ∈ edges ι r) : rev p ∈ edges ι r := by
  rcases p with ⟨S,j,i⟩
  obtain ⟨hc,hj,hi⟩ := (edge_mem _ _ _).mp hp
  apply (edge_mem _ _ _).mpr
  have hji : i ≠ j := by rintro rfl; contradiction
  have hpos : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  simp [move,hji,hj,card_insert_of_notMem (show j ∉ S.erase i by simp [hj]),
    card_erase_of_mem hi, ← hc, Nat.sub_add_cancel hpos]

private lemma rev_rev (p) (hp : p ∈ edges ι r) : rev (rev p) = p := by
  rcases p with ⟨S,j,i⟩
  obtain ⟨_,hj,hi⟩ := (edge_mem _ _ _).mp hp
  have he : move (move S i j) j i = S := by
    rw [move, move, erase_insert (show j ∉ S.erase i by simp [hj]),insert_erase hi]
  change (⟨move (move S i j) j i,j,i⟩ : Σ _ : Finset ι, ι × ι) = _
  rw [he]

lemma reverse_sum (r : ℕ) (F W : Finset ι → ℝ) :
    (∑ S ∈ powersetCard r univ, F S *
      ∑ j ∈ univ \ S, ∑ i ∈ S, W (move S i j)) =
    ∑ S ∈ powersetCard r univ, (∑ j ∈ univ \ S, ∑ i ∈ S, F (move S i j)) * W S := by
  let f (p : Σ _ : Finset ι, ι × ι) := F p.1 * W (rev p).1
  let g (p : Σ _ : Finset ι, ι × ι) := F (rev p).1 * W p.1
  have h : ∑ p ∈ edges ι r, f p = ∑ p ∈ edges ι r, g p := by
    apply sum_nbij' rev rev rev_mem rev_mem rev_rev rev_rev
    intro p hp
    simp only [g,f,rev_rev p hp]
  simpa only [edges,sum_sigma,sum_product,Finset.mul_sum,Finset.sum_mul,
    rev,f,g] using h

omit [Fintype ι] in
private lemma count_move (B S : Finset ι) (i j : ι) (hi : i ∈ S) (hj : j ∉ S) :
    (move S i j \ B).card + (if i ∉ B then 1 else 0) + (if j ∈ B then 1 else 0) =
    (S \ B).card + 1 := by
  have hx : move S i j \ B =
      if j ∈ B then S.erase i \ B else insert j (S.erase i \ B) := by
    split <;> ext x <;> simp [move] <;> grind
  have hy : (S.erase i \ B).card + (if i ∉ B then 1 else 0) = (S \ B).card := by
    by_cases h : i ∈ B
    · rw [ite_eq_right (not_not.mpr h),Nat.add_zero]
      congr 1
      ext x
      simp
      grind
    have he : S.erase i \ B = (S \ B).erase i := by ext x; simp [and_assoc]
    rw [he,ite_eq_left h,card_erase_of_mem (mem_sdiff.mpr ⟨hi,h⟩)]
    have : 0 < (S \ B).card := card_pos.mpr ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
    omega
  rw [hx]
  by_cases h : j ∈ B
  · rw [ite_eq_left h,ite_eq_left h,hy]
  rw [ite_eq_right h,ite_eq_right h,card_insert_of_notMem (show j ∉ S.erase i \ B by simp [hj])]
  omega

def shell (B : Finset ι) (k : ℕ) (S : Finset ι) : ℝ :=
  if (S \ B).card = k then 1 else 0

def previous (B : Finset ι) (k : ℕ) (S : Finset ι) : ℝ :=
  if (S \ B).card + 1 = k then 1 else 0

omit [Fintype ι] in
private lemma edge_bound (B S : Finset ι) (i j : ι) (hi : i ∈ S) (hj : j ∉ S)
    (k : ℕ) :
    shell B k (move S i j) ≤
      (if i ∉ B then (1:ℝ) else 0) * (if j ∈ B then (1:ℝ) else 0) * shell B (k+1) S +
      ((if i ∉ B then (1:ℝ) else 0) + (if j ∈ B then (1:ℝ) else 0)) * shell B k S +
      previous B k S := by
  have h := count_move B S i j hi hj
  unfold shell previous
  by_cases h1 : i ∈ B <;> by_cases h2 : j ∈ B <;>
    simp [h1,h2] at h ⊢ <;> split_ifs <;> norm_num <;> omega

lemma degree (B S : Finset ι) (hB : B.card = r) (hS : S.card = r) (k : ℕ) :
    (∑ j ∈ univ \ S, ∑ i ∈ S, shell B k (move S i j)) ≤
      ((k:ℝ)+1)^2 * shell B (k+1) S +
      (k:ℝ) * Fintype.card ι * shell B k S +
      r * ((Fintype.card ι:ℝ) - r) * previous B k S := by
  let u (i : ι) := if i ∉ B then (1:ℝ) else 0
  let v (j : ι) := if j ∈ B then (1:ℝ) else 0
  let d := (S \ B).card
  have hu : ∑ i ∈ S, u i = (d:ℝ) := by
    have he : S.filter (· ∉ B) = S \ B := by ext x; simp
    simp only [u,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,d]
  have hv : ∑ j ∈ univ \ S, v j = (d:ℝ) := by
    have he : (univ \ S).filter (· ∈ B) = B \ S := by ext x; simp [and_comm]
    have hc : (B \ S).card = d := card_sdiff_comm (hB.trans hS.symm)
    simp only [v,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,hc]
  have hc : ((univ \ S).card:ℝ) = Fintype.card ι - (r:ℝ) := by
    rw [cast_card_sdiff (subset_univ S),card_univ,hS]
  refine (sum_le_sum (s := univ \ S) fun j hj => sum_le_sum (s := S) fun i hi =>
    edge_bound B S i j hi (mem_sdiff.mp hj).2 k).trans ?_
  change (∑ j ∈ univ \ S, ∑ i ∈ S, (u i * v j * shell B (k+1) S +
    (u i + v j) * shell B k S + previous B k S)) ≤ _
  have hs (l : ℕ) : (d:ℝ) * shell B l S = l * shell B l S := by
    unfold shell
    split
    · rename_i h
      simp [d,h]
    simp
  apply le_of_eq
  simp only [sum_add_distrib, ← Finset.sum_mul,hu,sum_const,nsmul_eq_mul,
    hS,hc,← Finset.mul_sum,hv]
  have hh : (d:ℝ)^2 * shell B (k+1) S = ((k:ℝ)+1)^2 * shell B (k+1) S := by
    unfold shell
    split <;> simp [d, *]
  linear_combination hh + (Fintype.card ι:ℝ) * hs k

def mass (A : Frame ι r) (B : Finset ι) (k : ℕ) : ℝ :=
  ∑ S ∈ powersetCard r univ, shell B k S * weight A S

def prev (A : Frame ι r) (B : Finset ι) (k : ℕ) : ℝ :=
  ∑ S ∈ powersetCard r univ, previous B k S * weight A S

lemma prev_zero (A : Frame ι r) (B : Finset ι) : prev A B 0 = 0 := by
  simp [prev,previous]
lemma prev_succ (A : Frame ι r) (B : Finset ι) (k : ℕ) : prev A B (k+1) = mass A B k := by
  simp [prev,previous,mass,shell]
lemma mass_nn (A : Frame ι r) (B : Finset ι) (k : ℕ) : 0 ≤ mass A B k := by
  exact sum_nonneg fun S _ => mul_nonneg (by unfold shell; split <;> norm_num) (weight_nn A S)

lemma mass_zero (A : Frame ι r) (B : Finset ι) (hB : B.card = r) :
    mass A B 0 = weight A B := by
  unfold mass
  rw [sum_eq_single_of_mem B (mem_powersetCard.mpr ⟨subset_univ _,hB⟩)]
  · simp [shell]
  intro S hS hn
  have hc := (mem_powersetCard.mp hS).2
  have he : (S \ B).card ≠ 0 := by
    intro hz
    exact hn (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz))
      (hB.trans hc.symm).le)
  simp [shell,he]

theorem recurrence (A : Frame ι r) (D : ℝ) (hbad : Loss A D)
    (B : Finset ι) (hB : B.card = r) (k : ℕ) :
    D * mass A B k ≤ ((k:ℝ)+1)^2 * mass A B (k+1) +
      (k:ℝ) * Fintype.card ι * mass A B k +
      r * ((Fintype.card ι:ℝ) - r) * prev A B k := by
  calc
    D * mass A B k = ∑ S ∈ powersetCard r univ, shell B k S * (D * weight A S) := by
      rw [mass,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ S ∈ powersetCard r univ, shell B k S *
          ∑ j ∈ univ \ S, ∑ i ∈ S, weight A (move S i j) := by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        (local_exchange A D hbad S (mem_powersetCard.mp hS).2)
        (by unfold shell; split <;> norm_num)
    _ ≤ _ := by
      rw [reverse_sum]
      simp only [mass,prev,Finset.mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro S hS
      refine (mul_le_mul_of_nonneg_right (degree B S hB (mem_powersetCard.mp hS).2 k)
        (weight_nn _ _)).trans ?_
      exact le_of_eq (by ring)

private lemma scalar_step (d n p k x y : ℝ) (hd : 0 < d) (hp : p ≤ n^2 / 4)
    (hp0 : 0 ≤ p) (hn : 0 ≤ n) (hk : 0 ≤ k) (hkn : 3*n*k ≤ d)
    (hx : 0 ≤ x) (hxy : d/2*y ≤ k^2*x) :
    p * y ≤ d/6 * x := by
  apply le_of_mul_le_mul_left _ hd
  have h1 := mul_le_mul_of_nonneg_left hxy hp0
  have h2 := mul_le_mul_of_nonneg_right hp (show 0 ≤ k^2*x by positivity)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ 3*n*k by positivity) hkn 2) hx
  nlinarith only [h1,h2,h3,mul_nonneg (sq_nonneg d) hx]

lemma step (A : Frame ι r) (D : ℝ) (hD : 0 < D) (hbad : Loss A D)
    (B : Finset ι) (hB : B.card = r) (k : ℕ)
    (hk : 3*(Fintype.card ι:ℝ)*k ≤ D) :
    D/2 * mass A B k ≤ ((k:ℝ)+1)^2 * mass A B (k+1) := by
  induction k with
  | zero =>
    have hh := recurrence A D hbad B hB 0
    rw [prev_zero,Nat.cast_zero] at hh
    rw [Nat.cast_zero]
    linarith only [hh,mul_nonneg hD.le (mass_nn A B 0)]
  | succ k ih =>
    let n := (Fintype.card ι:ℝ)
    have hn : 0 ≤ n := by unfold n; positivity
    have hr : (r:ℝ) ≤ n := by
      unfold n
      exact_mod_cast hB.symm.le.trans (card_le_univ _)
    have hkn : 3*n*k ≤ D := (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ k)) (by positivity)).trans hk
    have hprev := scalar_step D n (r*(n-r)) (k+1:ℕ) _ _ hD
      (by nlinarith [sq_nonneg (n - 2*r)]) (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
      hn (by positivity) hk (mass_nn A B (k+1))
      (by simpa only [Nat.cast_add,Nat.cast_one] using ih hkn)
    have hh := recurrence A D hbad B hB (k+1)
    rw [prev_succ] at hh
    have hz := mul_le_mul_of_nonneg_right hk (mass_nn A B (k+1))
    unfold n at hprev
    linarith only [hh,hz,hprev]

lemma mass_lower (A : Frame ι r) (D : ℝ) (hD : 0 < D) (hbad : Loss A D)
    (B : Finset ι) (hB : B.card = r) (hw : weight A B = 1)
    (L : ℕ) (hL : 3*(Fintype.card ι:ℝ)*((L-1:ℕ):ℝ) ≤ D) :
    ∀ j : ℕ, j ≤ L → (D/2)^j ≤ (Nat.factorial j:ℝ)^2 * mass A B j := by
  intro j hj
  induction j with
  | zero => simp [mass_zero A B hB,hw]
  | succ j ih =>
    have hs := step A D hD hbad B hB j
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : j ≤ L-1))
        (by positivity)).trans hL)
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
    have hm := mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity : 0 ≤ D/2)
    have hm' := mul_le_mul_of_nonneg_left hs (sq_nonneg (Nat.factorial j:ℝ))
    linarith only [hm,hm']

#print axioms recurrence
#print axioms mass_lower
end RA18.Radial
