module
public import Mathlib
@[expose] public section
/-! A one-real-variable test for extreme values of the signed cycle ratio.
The hypothesis of compactness concerns only the maximizing level set. -/
namespace RA18.Seven.Fiber
open Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

def feasible {ι : Type} (V : Set ℝ) (g : ι → ℝ → ℝ) : Set ℝ :=
  {x | x ∈ V ∧ ∀ i, g i x ≤ 0}

def root (g : ℝ → ℝ) (x : ℝ) := g ≠ 0 ∧ g x = 0

theorem candidate {ι : Type} [Finite ι] {V : Set ℝ} (ho : IsOpen V)
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (S L s l : ℝ → ℝ) (hs : ∀ y, HasDerivAt S (s y) y)
    (hl : ∀ y, HasDerivAt L (l y) y)
    (hp : ∀ y ∈ V, 0 < S y ∧ 0 < L y)
    (q : ℝ → ℝ) (hq : ∀ y, q y = 2 * s y * L y - S y * l y)
    (M : ℝ) (hm : ∀ y ∈ feasible V g, S y ^ 2 / L y ≤ M)
    (hc : IsCompact {y ∈ feasible V g | S y ^ 2 / L y = M})
    (he : {y ∈ feasible V g | S y ^ 2 / L y = M}.Nonempty) :
    ∃ y ∈ feasible V g, S y ^ 2 / L y = M ∧
      ((∃ i, root (g i) y) ∨ root q y) := by
  obtain ⟨x,hx,ht⟩ := hc.exists_isLeast he
  obtain ⟨hgood,hmax⟩ := hx
  refine ⟨x,hgood,hmax,?_⟩
  by_cases h : ∃ i, root (g i) x
  · exact Or.inl h
  right
  have hin : ∀ᶠ z in 𝓝 x, ∀ i, g i z ≤ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : g i = 0
    · exact Eventually.of_forall (fun z => by simp [hi])
    have hx0 : g i x < 0 := lt_of_le_of_ne (hgood.2 i) (fun hz => h ⟨i,hi,hz⟩)
    exact ((hg i).continuousAt.eventually (gt_mem_nhds hx0)).mono fun z hz => le_of_lt hz
  have near : ∀ᶠ z in 𝓝 x, z ∈ feasible V g := (ho.eventually_mem hgood.1).and hin
  let f := fun y => S y ^ 2 / L y
  have loc : IsLocalMax f x := near.mono fun z hz => (hm z hz).trans_eq hmax.symm
  have diff (y) (hy : y ∈ feasible V g) :
      HasDerivAt f (S y * q y / L y ^ 2) y := by
    have d := ((hs y).pow 2).div (hl y) (hp y hy.1).2.ne'
    rw [hq]
    convert d using 1
    simp only [Pi.pow_apply]
    push_cast
    ring
  have heq : q x = 0 := by
    have hz := loc.hasDerivAt_eq_zero (diff _ hgood)
    have hx0 := hp x hgood.1
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
      (pow_ne_zero _ hx0.2.ne'))).resolve_left hx0.1.ne'
  refine ⟨?_,heq⟩
  intro hz
  obtain ⟨ε,hε,ball⟩ := Metric.eventually_nhds_iff.mp near
  let a := x - ε/2
  have ha : a < x := by unfold a; linarith
  have interval (z) (hz : z ∈ Set.Icc a x) : z ∈ feasible V g := by
    apply ball
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hz.2)]
    have hlow := hz.1
    unfold a at hlow
    linarith
  have dz (y) (hy : y ∈ feasible V g) : HasDerivAt f 0 y := by
    simpa [hz] using diff y hy
  obtain ⟨z,_,hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ha
    (fun z h => (dz z (interval z h)).continuousAt.continuousWithinAt)
    (fun z h => dz z (interval z (Set.Ioo_subset_Icc_self h)))
  have ef : f x = f a := sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
    (sub_pos.mpr ha).ne')
  exact ha.not_ge (ht ⟨interval a ⟨le_rfl,ha.le⟩,ef.symm.trans hmax⟩)

def quad (a b c t : ℝ) := a + b*t+c*t^2
def quart (a b c d e t : ℝ) := a+b*t+c*t^2+d*t^3+e*t^4
def numer (a b c A B C D E t : ℝ) := quart
  (2*b*A-a*B) (4*c*A+b*B-2*a*C) (3*c*B-3*a*D)
  (2*c*C-b*D-4*a*E) (c*D-2*b*E) t

lemma numerator (a b c A B C D E t : ℝ) :
    numer a b c A B C D E t =
    2 * (b + 2*c*t) * quart A B C D E t -
      quad a b c t * (B + 2*C*t+3*D*t^2+4*E*t^3) := by
  unfold numer quad quart
  ring

lemma affine (a b A B C t : ℝ) : numer a b 0 A B C 0 0 t =
    (2*b*A-a*B)+(b*B-2*a*C)*t := by
  unfold numer quart
  ring

lemma quad_diff (a b c t : ℝ) : HasDerivAt (quad a b c) (b+2*c*t) t := by
  unfold quad
  convert (((hasDerivAt_const t a).add ((hasDerivAt_id' t).const_mul b)).add
    (((hasDerivAt_id' t).pow 2).const_mul c)) using 1
  push_cast
  ring

lemma quart_diff (a b c d e t : ℝ) : HasDerivAt (quart a b c d e)
    (b+2*c*t+3*d*t^2+4*e*t^3) t := by
  unfold quart
  convert (((quad_diff a b c t).add (((hasDerivAt_id' t).pow 3).const_mul d)).add
    (((hasDerivAt_id' t).pow 4).const_mul e)) using 1
  · rfl
  push_cast
  ring

lemma quart_degree (a b c d e : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 4 ∧ (fun x => p.eval x) = quart a b c d e := by
  refine ⟨C a + C b * X + C c * X^2 + C d * X^3 + C e * X^4,?_,?_⟩
  · compute_degree
  · funext x
    simp [quart]

lemma points (f : ℝ → ℝ) (k : ℕ)
    (h : ∃ p : ℝ[X], p.natDegree ≤ k ∧ (fun t => p.eval t) = f) :
    ∃ U : Finset ℝ, U.card ≤ k ∧ ∀ t, root f t → t ∈ U := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨p.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans hp),?_⟩
  intro t hr
  have ne : p ≠ 0 := by
    intro h0
    apply hr.1
    ext x
    simp [h0]
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr hr.2)

theorem finite_candidates {n k : ℕ} (g : Fin n → ℝ → ℝ) (q : ℝ → ℝ)
    (hg : ∀ i, ∃ p : ℝ[X], p.natDegree ≤ 2 ∧ (fun t => p.eval t) = g i)
    (hq : ∃ p : ℝ[X], p.natDegree ≤ k ∧ (fun t => p.eval t) = q) :
    ∃ U : Finset ℝ, U.card ≤ n * 2 + k ∧
      ∀ t, ((∃ i, root (g i) t) ∨ root q t) → t ∈ U := by
  choose A ha hb using fun i => points (g i) 2 (hg i)
  obtain ⟨B,hB,hB'⟩ := points q k hq
  refine ⟨(univ.biUnion A) ∪ B,?_,?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ hB)
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s := univ) (f := fun i => (A i).card) (g := fun _ => 2)
      (fun i _ => ha i))
  · rintro t (⟨i,hi⟩|ht)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hb _ _ hi⟩)
    exact mem_union_right _ (hB' t ht)

end
end RA18.Seven.Fiber
