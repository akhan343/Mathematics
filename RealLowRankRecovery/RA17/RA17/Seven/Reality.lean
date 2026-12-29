module

public import RA17.Seven.Defs
public import RA17.Bands.Reality
public import RA17.Bands.Generic

/-!
# Thirty-nine real trace probes from conjugate band tests

The first and last bands have one test each. Reversal preserves every
quota. The coordinates of the resulting real map recover both parts of
every complex equation when the input has the prescribed reality.
-/

@[expose] public section
noncomputable section
namespace RA17.Seven

/-- Generate all test coefficients simultaneously, with two free
coordinates reserved for normalizing the active bands. -/
theorem generic :
    ∃ (q : Key → ℂ) (a b : ℂ), (∀ s, q (reflect s) = star (q s)) ∧
      AlgebraicIndependent ℚ (Sum.elim q (fun x : Bool => if x then a else b)) := by
  obtain ⟨x,hx⟩ := Bands.Generic.independent_reals (Key ⊕ Bool)
  let s : Key ⊕ Bool → Key ⊕ Bool := Sum.map reflect id
  have hs : Function.Involutive s := by
    rintro (⟨i,j,k⟩|b)
    · simp [s,reflect]
    · rfl
  let y : Key ⊕ Bool → ℂ := fun i => x i
  have hy : AlgebraicIndependent ℚ y :=
    hx.map' (f := Complex.ofRealHom.toRatAlgHom) Complex.ofReal_injective
  let v (i) := y i + y (s i) + Complex.I * (y i - y (s i))
  refine ⟨fun i => v (.inl i),v (.inr true),v (.inr false),?_,?_⟩
  · intro i
    change v (s (.inl i)) = star (v (.inl i))
    simp only [v,hs _,y,Complex.star_def,map_add,map_sub,map_mul,Complex.conj_ofReal,
      Complex.conj_I]
    ring
  · have he : Sum.elim (fun i => v (.inl i))
        (fun b : Bool => if b then v (.inr true) else v (.inr false)) = v := by
      funext i
      rcases i with _|(_|_) <;> rfl
    rw [he]
    exact Bands.Generic.mix _ hs y hy

theorem toBands_rank_four {X : Mat 7} (hX : X.rank ≤ 4) :
    (Bands.toBands 6 X).rank ≤ 4 := by
  obtain ⟨L,R,rfl⟩ := (rank_le_iff X).mp hX
  let U : Matrix (Fin 7) (Fin 4) ℂ := Matrix.of fun i a =>
    ⟨L i a + L i.rev a, L i a - L i.rev a⟩
  let V : Matrix (Fin 4) (Fin 7) ℂ := Matrix.of fun a j =>
    ⟨(R a j + R a j.rev)/2, (R a j - R a j.rev)/2⟩
  refine (Matrix.rank_le_iff_exists_eq_mul _ 4).mpr ⟨U,V,?_⟩
  apply Matrix.ext
  intro i j
  apply Complex.ext <;>
    simp [Bands.toBands,Matrix.mul_apply,Fin.sum_univ_succ,U,V] <;> ring

theorem reverse_quota (z : Fin 13) : quota z.rev = quota z := by
  revert z
  decide

theorem quota_le_five (z : Fin 13) : quota z ≤ 5 := by
  revert z
  decide

/-- Reversing a signed band conjugates each sample. -/
theorem reverse_sample (q : Key → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (A : Mat7) (ha : ∀ i j, A i.rev j.rev = star (A i j))
    (z : Fin 13) (l : Fin 5) :
    sample q A z.rev l = star (sample q A z l) := by
  symm
  simp only [sample,star_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  have hs : idx i.rev j.rev = z.rev ↔ idx i j = z := by
    simp only [Fin.ext_iff,idx,Fin.val_rev]
    omega
  have hc : q (z.rev,l,i.rev) = star (q (z,l,i)) := hq (z,l,i)
  change star (if idx i j = z then q (z,l,i) * A i j else 0) =
    if idx i.rev j.rev = z.rev then q (z.rev,l,i.rev) * A i.rev j.rev else 0
  simp only [hs,hc,ha]
  split <;> simp [star_mul,mul_comm]

abbrev BandIndex := Σ z : Fin 13, Fin (quota z)

theorem band_count : Fintype.card BandIndex = 39 := by
  simp only [BandIndex,Fintype.card_sigma,Fintype.card_fin]
  decide

def sampleMap (q : Key → ℂ) (z : Fin 13) (l : Fin 5) : Mat7 →ₗ[ℝ] ℂ where
  toFun A := sample q A z l
  map_add' A B := by
    simp [sample,mul_add,ite_add_ite,← Finset.sum_add_distrib]
  map_smul' a A := by
    simp [sample,Finset.smul_sum,smul_ite,mul_left_comm]

def bandForm (q : Key → ℂ) (a : BandIndex) : Mat 7 →ₗ[ℝ] ℝ :=
  (Complex.reLm + Complex.imLm).comp
    ((sampleMap q a.1 ⟨a.2.val,a.2.isLt.trans_le (quota_le_five _)⟩).comp (Bands.toBands 6))

theorem valid_of_bandForm (q : Key → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (X : Mat 7) (h : ∀ a : BandIndex, bandForm q a X = 0) :
    Valid q (Bands.toBands 6 X) := by
  have hf (z : Fin 13) (l : Fin 5) (hl : l.val < quota z) :
      (sample q (Bands.toBands 6 X) z l).re + (sample q (Bands.toBands 6 X) z l).im = 0 :=
    h ⟨z,⟨l.val,hl⟩⟩
  intro z l hl
  have h1 := hf z l hl
  have h2 := hf z.rev l (by rwa [reverse_quota])
  rw [reverse_sample q hq _ (Bands.toBands_reality X),Complex.star_def,
    Complex.conj_re,Complex.conj_im] at h2
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

/-- Real trace probes including one coordinate for each active slot. -/
def bandProbes (q : Key → ℂ) : Fin 39 → Mat 7 :=
  probes (LinearMap.pi fun i => bandForm q ((Fintype.equivFinOfCardEq band_count).symm i))

theorem bandProbes_uniform (q : Key → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (h : ∀ A : Mat7, A.rank ≤ 4 → Valid q A →
      (∀ i j, A i.rev j.rev = star (A i j)) → A = 0) :
    Uniform 2 (bandProbes q) := by
  apply (uniform_iff _).mpr
  intro X hX hz
  rw [bandProbes,measure_probes] at hz
  have hf : ∀ a : BandIndex, bandForm q a X = 0 := by
    intro a
    have ha := congrFun hz (Fintype.equivFinOfCardEq band_count a)
    simpa only [LinearMap.pi_apply,Equiv.symm_apply_apply,Pi.zero_apply] using ha
  apply Bands.toBands_injective 6
  rw [map_zero]
  exact h _ (toBands_rank_four hX) (valid_of_bandForm q hq X hf) (Bands.toBands_reality X)

theorem realize (q : Key → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (h : ∀ A : Mat7, A.rank ≤ 4 → Valid q A →
      (∀ i j, A i.rev j.rev = star (A i j)) → A = 0) :
    mu 7 2 ≤ 39 :=
  mu_le ⟨bandProbes q,bandProbes_uniform q hq h⟩

#print axioms generic
#print axioms toBands_rank_four
#print axioms reverse_quota
#print axioms quota_le_five
#print axioms reverse_sample
#print axioms band_count
#print axioms valid_of_bandForm
#print axioms bandProbes_uniform
#print axioms realize

end RA17.Seven
