module
public import FR09.CrossCounts
public import FR09.Family

/-!
# Two finite fields with arbitrary odd orders

Pull two arrays on the nine product relations back to the additive group
of the two fields. Their off-diagonal correlations are exactly the weighted
sums obtained from the two intersection tables.
-/
@[expose] public section
noncomputable section
namespace FR09.Cross

open Matrix

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field G] [Fintype G] [DecidableEq G]

private def label (x : F × G) : Idx := (tag x.1,tag x.2)

private theorem label_zero (x : F × G) : label x = 0 ↔ x = 0 := by
  simp [label,Prod.ext_iff,tag_zero]

private theorem label_neg (x : F × G) :
    label (-x) = opp (Fintype.card F) (Fintype.card G) (label x) :=
  Prod.ext (tag_neg _) (tag_neg _)

private theorem product_intersection (hf : Odd (Fintype.card F)) (hg : Odd (Fintype.card G))
    (x y : F × G) (f : Idx → Idx → ℂ) :
    (∑ z, f (label (x-z)) (label (y-z))) =
      ∑ i, ∑ j, (weight (Fintype.card F) (Fintype.card G) (label (x-y)) i j : ℂ) * f i j := by
  let g (i j : Fin 3) := ∑ z, f (i,tag (x.2-z)) (j,tag (y.2-z))
  have he (i j : Fin 3) : g i j =
      ∑ u, ∑ v, (count (Fintype.card G) (tag (x.2-y.2)) u v : ℂ) * f (i,u) (j,v) :=
    intersection hg x.2 y.2 (fun u v => f (i,u) (j,v))
  rw [Fintype.sum_prod_type]
  change (∑ z, g (tag (x.1-z)) (tag (y.1-z))) = _
  rw [intersection hf x.1 y.1 g]
  simp only [he,Fintype.sum_prod_type,weight,label,Prod.fst_sub,Prod.snd_sub,
    Nat.cast_mul,Finset.mul_sum,mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem corr_total (hf : Odd (Fintype.card F)) (hg : Odd (Fintype.card G))
    (a b : Idx → ℂ) (s : F × G) :
    corr (fun x => a (label x)) (fun x => b (label x)) s =
      total (Fintype.card F) (Fintype.card G) a b (label (0-s)) := by
  have he := corr_entry (fun x => a (label x)) (fun x => b (label x)) 0 s
  rw [sub_zero] at he
  rw [← he]
  simp only [Matrix.add_apply,Matrix.mul_apply,conjTranspose_apply,circulant_apply,
    ← Finset.sum_add_distrib]
  exact product_intersection hf hg 0 s (fun i j => a i * star (a j) + b i * star (b j))

/-- The nine-relation criterion gives a frame in the product dimension for any
two odd prime powers, including equal powers and either residue modulo four. -/
theorem frame {p q : ℕ} (hp : IsPrimePow p) (hq : IsPrimePow q)
    (hop : Odd p) (hoq : Odd q) {a b : Idx → ℂ} (h : Good p q a b)
    (hz : ∀ t, t ≠ 0 → total p q a b t = 0) : ExistsETF (p*q) := by
  classical
  obtain ⟨K,_,_,hK⟩ := field_of_pp hp
  obtain ⟨L,_,_,hL⟩ := field_of_pp hq
  subst p q
  have ha : Admissible (fun x : K × L => a (label x)) (fun x => b (label x)) := by
    refine ⟨?_,?_,?_,fun x => h.unitB _⟩
    · rw [(label_zero _).mpr rfl,h.zero]
    · intro x
      rw [label_neg,h.reflection]
    · intro x hx
      exact h.unitA _ (mt (label_zero x).mp hx)
  rw [← Fintype.card_prod]
  apply complementary_frame ha
  intro s
  by_cases hs : s = 0
  · simpa [hs] using Cert.corr_zero ha
  rw [ite_eq_right hs,corr_total hop hoq]
  apply hz
  exact mt (label_zero _).mp (sub_ne_zero.mpr (Ne.symm hs))

#print axioms frame

end FR09.Cross

