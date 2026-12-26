module
public import SP03.SymCompressFinal
public import SP03.SymPlaceRows

/-! Transfer of *spanning* through a single prime-field sample. No lifting
of the chosen sample chart is required. Use one formal lift per monomial,
so the residual coefficient minor is the identity. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Transfer
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place Window

set_option maxHeartbeats 2000000
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type} [Field K] {d : ℕ}

def exps (σ : Type) [Fintype σ] [DecidableEq σ] : ℕ → Finset (σ →₀ ℕ)
  | 0 => {0}
  | n+1 => exps σ n ∪ Finset.univ.biUnion fun i : σ =>
      (exps σ n).image (fun e => Finsupp.single i 1 + e)

theorem mon_word {e : σ →₀ ℕ} (h : e ∈ exps σ d) :
    monomial e (1:K) ∈ words σ K d := by
  induction d generalizing e with
  | zero =>
    simp only [exps,Finset.mem_singleton] at h
    subst e
    exact one_word 0
  | succ n ih =>
    rw [exps,Finset.mem_union] at h
    rcases h with h|h
    · exact increasing _ (Nat.le_succ _) (ih h)
    obtain ⟨i,_,k⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp k
    simpa only [X,monomial_mul_monomial,one_mul] using! times (ih m) i

theorem word_span (d : ℕ) :
    words σ K d ≤ Submodule.span K
      (Set.range fun e : ↥(exps σ d) => monomial e.val (1:K)) := by
  induction d with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = 1)
    exact Submodule.subset_span ⟨⟨0,by simp [exps]⟩,rfl⟩
  | succ n ih =>
    let V := Submodule.span K
      (Set.range fun e : ↥(exps σ (n+1)) => monomial e.val (1:K))
    apply grow_le
    · refine ih.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨e,rfl⟩
      exact Submodule.subset_span ⟨⟨e.val,Finset.mem_union_left _ e.property⟩,rfl⟩
    intro i
    have l : words σ K n ≤ V.comap (LinearMap.mulLeft K (X i)) := by
      refine ih.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨e,rfl⟩
      change X i * monomial e.val (1:K) ∈ V
      rw [X,monomial_mul_monomial,one_mul]
      exact Submodule.subset_span ⟨⟨_,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩⟩)⟩,rfl⟩
    exact fun _ k => l k

theorem span_transfer {D : Type} [CommRing D] (φ : D →+* ℂ) (inj : Function.Injective φ)
    (g : D →+* K) {V : Space σ ℂ}
    (lift : ∀ p ∈ words σ K d, ∃ q : MvPolynomial σ D,
      MvPolynomial.map g q = p ∧ MvPolynomial.map φ q ∈ words σ ℂ d ∧
      MvPolynomial.map φ q ∈ V) :
    words σ ℂ d ≤ V := by
  let E := ↥(exps σ d)
  let r := Fintype.card E
  let ι := (Fintype.equivFin E).symm
  let u (i : Fin r) := (ι i).val
  choose v hv hw ht using fun i => lift _ (mon_word (show u i ∈ exps σ d from (ι i).property))
  have a : g.mapMatrix (selected v u) = 1 := by
    ext i j
    change g ((v j).coeff (u i)) = _
    rw [← MvPolynomial.coeff_map,hv,coeff_monomial,Matrix.one_apply]
    have t : Function.Injective u := Subtype.val_injective.comp ι.injective
    simp only [t.eq_iff,eq_comm]
  have nz : g (selected v u).det ≠ 0 := by rw [RingHom.map_det,a,det_one]; exact one_ne_zero
  let W := Submodule.span ℂ (Set.range fun i => MvPolynomial.map φ (v i))
  have small : W ≤ words σ ℂ d := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw i)
  have s : finrank ℂ W = r :=
    (finrank_span_eq_card (independent_minor φ inj g nz)).trans (Fintype.card_fin _)
  let : Module.Finite ℂ (words σ ℂ d) := Module.Finite.iff_fg.mpr (fg_words _)
  have m : finrank ℂ (words σ ℂ d) ≤ r := by
    let f (e : E) := monomial e.val (1 : ℂ)
    let : Module.Finite ℂ (Submodule.span ℂ (Set.range f)) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range f))
    exact (Submodule.finrank_mono (word_span d)).trans (finrank_range_le_card f)
  have b : W = words σ ℂ d := Submodule.eq_of_le_of_finrank_le small (m.trans s.ge)
  rw [← b]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ht i)

#print axioms span_transfer

end SP03.SymmetricCut.Compressed.Transfer
end
