module
public import FR11.ObstructionInk

/-!
# Classes of indistinguishable roots

Two labels are twins if transposing them preserves the color on each split.
Each class is represented by a product of absolute determinants. It is
unchanged by unit scalings, and vanishes exactly on its projective roots.
-/
@[expose] public section
noncomputable section
namespace FR11.Products
open Finset Polynomial
open FR11.Sextic (Fac fac_norm fac_snd_ne lin lin_split key)
variable {n : ℕ}

def Twin (c : Color n) (i j : Label n) : Prop :=
  ∀ s, c s = c (s.map (Equiv.swap i j).toEmbedding)

theorem twin_refl (c : Color n) (i : Label n) : Twin c i i := by
  intro s
  rw [Equiv.swap_self]
  exact (congrArg c Finset.map_refl).symm

theorem Twin.symm {c : Color n} {i j : Label n} (h : Twin c i j) : Twin c j i := by
  intro s
  rw [Equiv.swap_comm]
  exact h s

theorem twin_relabel {c c' : Color n} {e : Equiv.Perm (Label n)}
    (hc : ∀ s, c s = c' (s.map e.toEmbedding)) (i j : Label n) :
    Twin c i j ↔ Twin c' (e i) (e j) := by
  have hm (s : Block n) :
      (s.map (Equiv.swap i j).toEmbedding).map e.toEmbedding =
      (s.map e.toEmbedding).map (Equiv.swap (e i) (e j)).toEmbedding := by
    rw [map_map, map_map]
    congr 1
    apply Function.Embedding.ext
    intro k
    change e (Equiv.swap i j k) = Equiv.swap (e i) (e j) (e k)
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def, apply_ite e, apply_ite e]
    simp only [e.injective.eq_iff]
  constructor
  · intro h t
    obtain ⟨s,rfl⟩ : ∃ s : Block n, s.map e.toEmbedding = t := by
      refine ⟨t.map e.symm.toEmbedding, ?_⟩
      ext
      simp [mem_map_equiv]
    rw [← hm, ← hc, ← hc]
    exact h s
  · intro h s
    rw [hc, hc, hm]
    exact h _

theorem Twin.trans {c : Color n} {i j k : Label n} (h : Twin c i j) (h' : Twin c j k) :
    Twin c i k := by
  by_cases hi : k = i
  · subst k
    exact twin_refl _ _
  by_cases hj : k = j
  · subst k
    exact h
  have h'' := (twin_relabel (e := Equiv.swap i j) h j k).mp h'
  rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi hj] at h''

theorem twin_neg (c : Color n) (i j : Label n) : Twin (-c) i j ↔ Twin c i j := by
  simp [Twin]

theorem twin_all {c : Color n} (h : ∀ i j, Twin c i j) (e : Equiv.Perm (Label n)) :
    ∀ s, c s = c (s.map e.toEmbedding) := by
  induction e using Equiv.Perm.swap_induction_on with
  | one => intro s; exact (congrArg c Finset.map_refl).symm
  | swap_mul e i j _ ih =>
    intro s
    exact (ih s).trans (by
      have q := h i j (s.map e.toEmbedding)
      rw [map_map] at q
      exact q)

def gap (y w : Fac) : ℝ := ‖y.val.1 * w.val.2 - y.val.2 * w.val.1‖

theorem gap_key {y y' : Fac} (he : key y = key y') (w : Fac) :
    gap y w = gap y' w := by
  obtain ⟨a,_,ha⟩ := lin_split y
  obtain ⟨b,hb,he'⟩ := lin_split y'
  have h : lin y = C (a/b) * lin y' := by
    rw [ha, he, he', ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hb]
  have h₁ : y.val.1 = (a/b) * y'.val.1 := by
    simpa [coeff_C_mul, lin, coeff_C_mul_X] using
      congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h₂ : y.val.2 = (a/b) * y'.val.2 := by
    simpa [coeff_C_mul, lin, coeff_C_mul_X] using
      congrArg (fun p : ℂ[X] => p.coeff 0) h
  have heq : y.val = (a/b) • y'.val := Prod.ext h₁ h₂
  have hn : ‖a/b‖ = 1 := by simpa [norm_smul] using (congrArg norm heq).symm
  rw [gap, h₁, h₂, mul_assoc, mul_assoc _ _ w.val.1, ← mul_sub, norm_mul, hn, one_mul]
  rfl

theorem key_gap {y w : Fac} (h : gap y w = 0) : key y = key w := by
  have he : y.val.1 * w.val.2 = y.val.2 * w.val.1 :=
    sub_eq_zero.mp (norm_eq_zero.mp h)
  by_cases hy : y.val.1 = 0
  · have hw : w.val.1 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (fac_snd_ne y hy)
      rw [← he, hy, zero_mul]
    simp [key, hy, hw]
  have hw : w.val.1 ≠ 0 := by
    intro e
    apply mul_ne_zero hy (fac_snd_ne w e)
    rw [he,e,mul_zero]
  simp only [key, hy, hw, ite_false, Option.some.injEq, neg_inj]
  field_simp
  linear_combination -he

namespace Net
variable (N : Net n) (B : SplitTest n)

theorem equal_twin (d : N.Fact) {i j : Label n}
    (h : key (N.factors d i) = key (N.factors d j)) : Twin (N.color B d) i j := by
  apply N.color_relabel B rfl
  intro k
  by_cases hi : k = i
  · simpa [hi] using h
  by_cases hj : k = j
  · simpa [hj] using h.symm
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

open Classical in
def code (d : N.Fact) (i : Label n) (w : Fac) : ℝ :=
  ∏ j, if Twin (N.color B d) i j then gap (N.factors d j) w else 1

theorem code_twin (d : N.Fact) (i j : Label n) :
    N.code B d i = N.code B d j ↔ Twin (N.color B d) i j := by
  classical
  constructor
  · intro h
    have hz : N.code B d i (N.factors d i) = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [twin_refl, gap, mul_comm]
    rw [h,code,prod_eq_zero_iff] at hz
    obtain ⟨k,_,hk⟩ := hz
    split_ifs at hk with ht
    · exact (ht.trans (N.equal_twin B d (key_gap hk))).symm
    · exact (one_ne_zero hk).elim
  · intro h
    funext w
    apply prod_congr rfl
    intro k _
    have ht : Twin (N.color B d) i k ↔ Twin (N.color B d) j k :=
      ⟨h.symm.trans, h.trans⟩
    simp only [ht]

theorem code_relabel {d d' : N.Fact} (h : N.signal d = N.signal d')
    {e : Equiv.Perm (Label n)} (he : ∀ i, key (N.factors d i) = key (N.factors d' (e i)))
    (i : Label n) : N.code B d i = N.code B d' (e i) := by
  classical
  funext w
  unfold code
  rw [← Equiv.prod_comp e (fun j =>
    if Twin (N.color B d') (e i) j then gap (N.factors d' j) w else 1)]
  apply prod_congr rfl
  intro j _
  simp only [twin_relabel (N.color_relabel B h he) i j, gap_key (he j)]

theorem code_neg {d d' : N.Fact} (hy : N.factors d' = N.factors d)
    (hc : N.scale d' = -N.scale d) : N.code B d' = N.code B d := by
  funext i w
  unfold code
  rw [N.color_neg B hy hc,hy]
  apply prod_congr rfl
  intro j _
  classical
  exact if_congr (twin_neg (N.color B d) i j) rfl rfl

theorem code_cont (hc : Continuous (N.color B)) (i : Label n) :
    Continuous (fun d => N.code B d i) := by
  classical
  apply continuous_pi
  intro w
  apply continuous_finsetProd
  intro j _
  have hcl : IsClopen {d | Twin (N.color B d) i j} :=
    (isClopen_discrete {c : Color n | Twin c i j}).preimage hc
  apply Continuous.if
  · simp [hcl.frontier_eq]
  · have h := (continuous_apply j).comp N.factors_cont
    exact ((h.subtypeVal.fst.mul continuous_const).sub
      (h.subtypeVal.snd.mul continuous_const)).norm
  · exact continuous_const

def sheets (hc : Continuous (N.color B)) :
    ProductCover.Sheets N.Fact (Label n) (Fac → ℝ) where
  base := N.signal
  code := N.code B
  hbase := N.signal_cont
  onto := N.signal_surj
  hcode := N.code_cont B hc
  transfer d d' h i := by
    obtain ⟨e,he⟩ := N.perm h
    exact ⟨e i, N.code_relabel B h he i⟩
  apart i j := by
    simp only [Ne, N.code_twin]
    exact (isClosed_discrete {c : Color n | ¬ Twin c i j}).preimage hc

end Net
end FR11.Products
