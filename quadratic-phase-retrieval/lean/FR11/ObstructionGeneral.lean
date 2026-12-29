module
public import FR11.ObstructionSelection

/-!
# The all-degree obstruction

A three-dimensional real net of complex binary forms of degree 2n must
contain a nonzero product of degree-n factors where the specified odd
balanced test vanishes.
-/
@[expose] public section
noncomputable section
namespace FR11.Products
open Finset Polynomial
open FR11.ProductCover (V S dim connected_S)
variable {n : ℕ}

namespace Net
variable (N : Net n) (B : SplitTest n)

theorem uniform_impossible
    (hv : ∀ d s, s ∈ halves n → B.val (N.left d s) (N.right d s) ≠ 0)
    (h : ∀ d i j, Twin (N.color B d) i j) (a : N.Fact) : False := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Block n))
    (show n ≤ univ.card (α := Label n) by simp [Label]; omega)
  have ht := mem_halves.mpr hs
  have hf : Continuous (fun d => N.color B d s) :=
    (continuous_apply s).comp (N.color_cont B hv)
  have he (d d' : N.Fact) (he : N.signal d = N.signal d') :
      N.color B d s = N.color B d' s := by
    obtain ⟨e,hk⟩ := N.perm he
    exact (N.color_relabel B he hk s).trans (twin_all (h d') e s).symm
  have ha := N.descended hf he a (N.anti a)
  rw [N.anti_color, Pi.neg_apply, color, ite_eq_left ht] at ha
  have hz : N.ink B a s = 0 := by omega
  have hsq := N.ink_sq B (hv a s ht)
  simp [hz] at hsq

theorem impossible [NeZero n]
    (hv : ∀ d s, s ∈ halves n → B.val (N.left d s) (N.right d s) ≠ 0) : False := by
  have hc := N.color_cont B hv
  obtain ⟨P⟩ := N.exists_selection B hc
  let : ConnectedSpace S := connected_S
  obtain ⟨d,_⟩ := N.signal_surj (Classical.arbitrary S)
  by_cases h : P.pick d = univ
  · apply N.uniform_impossible B hv _ d
    intro a i j
    have ha : P.pick a = univ := by
      apply (card_eq_iff_eq_univ _).mp
      rw [P.card a d, h, card_univ]
    exact (N.code_twin B a i j).mp (((P.mem a i).mp (by simp [ha])).trans
      ((P.mem a j).mp (by simp [ha])).symm)
  · have hcomp := P.compl d h
    have ht : P.pick d ∈ halves n := by
      apply mem_halves.mpr
      have hc' := P.card (N.anti d) d
      rw [hcomp, card_compl, show Fintype.card (Label n) = 2*n from Fintype.card_fin _] at hc'
      omega
    have ha := P.val hc d (N.anti d)
    rw [hcomp, N.anti_color, Pi.neg_apply, N.color_compl B d ht, color, ite_eq_left ht] at ha
    have hz : N.ink B d (P.pick d) = 0 := by omega
    have hsq := N.ink_sq B (hv d _ ht)
    simp [hz] at hsq

theorem split_zero [NeZero n] :
    ∃ x : S, ∃ f g : ℂ[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
    N.p x.val = f * g ∧ B.val f g = 0 := by
  have hv : ¬ (∀ d s, s ∈ halves n → B.val (N.left d s) (N.right d s) ≠ 0) := N.impossible B
  push Not at hv
  obtain ⟨d,s,hs,h⟩ := hv
  exact ⟨N.signal d,N.left d s,N.right d s,N.left_ne d s,N.right_ne d s,
    (N.left_family hs).1 d,(N.right_family hs).1 d,(N.left_right d s).symm,h⟩

end Net

def form (n : ℕ) : (Fin (2*n+1) → ℂ) →ₗ[ℝ] ℂ[X] :=
  (((degreeLT ℂ (2*n+1)).subtype).comp
    (degreeLTEquiv ℂ (2*n+1)).symm.toLinearMap).restrictScalars ℝ

theorem form_inj : Function.Injective (form n) :=
  Subtype.val_injective.comp (degreeLTEquiv ℂ (2*n+1)).symm.injective

theorem form_deg (x : Fin (2*n+1) → ℂ) : (form n x).natDegree ≤ 2*n := by
  have h : (form n x).degree < (2*n+1 : ℕ) :=
    mem_degreeLT.mp ((degreeLTEquiv ℂ (2*n+1)).symm x).property
  by_cases hz : form n x = 0
  · simp [hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr h)

/-- Restrict to a real three-space in the kernel of the quotient. -/
theorem split_obstruction {m : ℕ} (hm : m < 4*n) (R : ℂ[X] →ₗ[ℝ] Fin m → ℝ)
    (B : SplitTest n) :
    ∃ f g : ℂ[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
    R (f*g) = 0 ∧ B.val f g = 0 := by
  let : NeZero n := ⟨by omega⟩
  let T := R.comp (form n)
  have hn : Module.finrank ℝ V ≤ Module.finrank ℝ T.ker := by
    have h := T.finrank_range_add_finrank_ker
    have h' := T.range.finrank_le
    simp [Module.finrank_pi_fintype] at h h'
    rw [dim]
    omega
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hn
  let N : Net n :=
    ⟨(form n).comp (T.ker.subtype.comp j),
     form_inj.comp (Subtype.val_injective.comp hj), fun x => form_deg (j x).val⟩
  obtain ⟨x,f,g,hf,hg,df,dg,he,hb⟩ := N.split_zero B
  exact ⟨f,g,hf,hg,df,dg,he ▸ (show R (N.p x.val) = 0 from (j x.val).property),hb⟩

#print axioms split_obstruction

end FR11.Products
