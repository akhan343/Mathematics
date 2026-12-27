module
public import RA18.FlagsCount
@[expose] public section

/-! Finite mixture representation of the reversed coefficients. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def vfn (A : Frame ι r) (ρ : ℝ) (J : Finset (Fin r)) (x : Fin r → ι) :=
  ρ ^ J.card * J.card.factorial * labels (vol A) Jᶜ x

lemma avg_vfn (A : Frame ι r) (d w : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (hw : ∑ i, w i = 1)
    (ρ : ℝ) (hm : ∀ i, A i ≠ 0 → w i = ρ * d i)
    (J : Finset (Fin r)) (j : Fin r) :
    avg w j (vfn A ρ J) = vfn A ρ (insert j J) := by
  have hvol (I : Finset ι) : extend w (vol A) I =
      ρ * ((r - I.card : ℕ) : ℝ) * vol A I := by
    rw [mul_assoc,← vol_extend A d hd ha I,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · simp [hi]
    by_cases hz : A i = 0
    · simp [hi,vol_at_zero A hz (mem_insert_self i I)]
    simp [hi,hm i hz,mul_assoc]
  have he : avg w j (vfn A ρ J) =
      fun x => ρ ^ J.card * J.card.factorial * avg w j (labels (vol A) Jᶜ) x := by
    ext x
    simp only [avg,vfn,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  by_cases hj : j ∈ J
  · rw [avg_skip w hw _ _ (show j ∉ Jᶜ by simpa),insert_eq_of_mem hj]
    rfl
  have hj' : j ∈ Jᶜ := mem_compl.mpr hj
  have ht := avg_label w (vol A) (Jᶜ.erase j) (notMem_erase j _)
  rw [insert_erase hj'] at ht
  rw [ht]
  ext x
  simp only [vfn,compl_insert,card_insert_of_notMem hj,Nat.factorial_succ,
    Nat.cast_mul,pow_succ,labels]
  split
  · next hx =>
      have hc : r - ((Jᶜ.erase j).image x).card = J.card + 1 := by
        rw [hx,← compl_insert,card_compl,Fintype.card_fin,card_insert_of_notMem hj]
        have hle := card_le_univ (insert j J)
        rw [Fintype.card_fin,card_insert_of_notMem hj] at hle
        omega
      rw [hvol,hc]
      ring
  simp

private lemma vfn_shift (A : Frame ι r) (d w : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (hw : ∑ i, w i = 1)
    (ρ : ℝ) (hm : ∀ i, A i ≠ 0 → w i = ρ * d i)
    (I J K : Finset (Fin r)) (hK : K ⊆ J) :
    bracket (density w) (vfn A ρ I) (vfn A ρ J) =
      bracket (density w) (vfn A ρ (I ∪ K)) (vfn A ρ J) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert j K _ ih =>
    have hj : j ∈ J := hK (mem_insert_self _ _)
    rw [ih ((subset_insert j K).trans hK),union_insert,
      ← avg_vfn A d w hd ha hw ρ hm (I ∪ K) j,avg_symm,avg_vfn A d w hd ha hw ρ hm,
      insert_eq_of_mem hj]

def moments (r : ℕ) (ρ : ℝ) (M : ℕ → ℝ) (i : ℕ) :=
  ρ ^ r * ρ ^ i * (i.factorial : ℝ)^2 * (r-i).factorial * M (r-i)

theorem flag_gram (A : Frame ι r) (d w : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (hw : ∑ i, w i = 1)
    (ρ : ℝ) (hm : ∀ i, A i ≠ 0 → w i = ρ * d i) (I J : Finset (Fin r)) :
    bracket (density w) (vfn A ρ I) (vfn A ρ J) =
      moments r ρ (coeff A d) (I ∪ J).card := by
  have h := vfn_shift A d w hd ha hw ρ hm
  rw [h I J J (Subset.refl _),bracket_symm,h J (I ∪ J) I subset_union_left,union_comm J I]
  generalize I ∪ J = K
  have hc : Kᶜ.card = r - K.card := by rw [card_compl,Fintype.card_fin]
  have hK := card_le_univ K
  rw [Fintype.card_fin] at hK
  have hv := vol_norm A d w hw ρ hm Kᶜ
  rw [hc] at hv
  let t := ρ^K.card * K.card.factorial
  calc
    _ = t ^ 2 * bracket (density w) (labels (vol A) Kᶜ) (labels (vol A) Kᶜ) := by
      simp only [bracket,vfn,mul_sum,t]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [hv]
      unfold moments t
      have hρ : (ρ^K.card)^2 * ρ^(r-K.card) = ρ^r * ρ^K.card := by
        rw [sq,mul_assoc,← pow_add,Nat.add_sub_of_le hK,mul_comm]
      linear_combination
        (K.card.factorial : ℝ)^2 * (r-K.card).factorial * coeff A d (r-K.card) * hρ

theorem frame_score (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (hz : ∃ i, i ∉ L) {ρ : ℝ} (hp : 0 < ρ) (hb : ρ * (∑ i ∈ L, d i) ≤ 1)
    (q : ℕ → ℝ) (hq : ∀ k ≤ r, 0 ≤ score k q (fun _ => 1)) :
    0 ≤ score r q (moments r ρ (coeff A d)) := by
  obtain ⟨w,hp',hw,hm⟩ := pad A d hd L hl hz hp hb
  have he := nonneg (density w) (fun _ => prod_nonneg fun _ _ => hp' _)
    (univ : Finset (Fin r)) (vfn A ρ) (moments r ρ (coeff A d)) q
      (fun I _ J _ => flag_gram A d w hd ha hw ρ hm I J)
  simpa only [card_univ,Fintype.card_fin] using he (by simpa using hq)

#print axioms flag_gram
#print axioms frame_score
end RA18.Volume.Flags
