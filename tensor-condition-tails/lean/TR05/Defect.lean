import TR05.Condition

/-! A relation among ordinary first variations on an open set is an
obstruction to generic identifiability. We pull the good-locus polynomial
back to all real factors, then use analytic continuation. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter Set NLA.Proofs.TR06
namespace TR05
open NLA.Statements.TR06
variable {d : ℕ} {n : Fin d → ℕ}
abbrev Factors (n : Fin d → ℕ) := Fin 3 → (j : Fin d) → Fin (n j) → ℝ

private def total (p : Factors n) : Tensor n ℝ := ∑ i, Outer (p i)
private def evaluation (P : MvPolynomial (Entry n) ℂ) (p : Factors n) : ℂ :=
  MvPolynomial.eval (fun q => ((total p q : ℝ) : ℂ)) P

private theorem analytic_eval (P : MvPolynomial (Entry n) ℂ) :
    AnalyticOnNhd ℝ (evaluation P) univ := by
  intro p _
  unfold evaluation
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval_add]
    exact hP.add hQ
  | mul_X P q hP =>
    simp only [MvPolynomial.eval_mul,MvPolynomial.eval_X]
    apply hP.mul
    have ht : AnalyticAt ℝ (fun p : Factors n => total p q) p := by
      simp only [total,WithLp.ofLp_sum,Finset.sum_apply,Outer]
      apply Finset.analyticAt_fun_sum
      intro i _
      apply Finset.analyticAt_fun_prod
      intro j _
      exact ((Model.factorEntry q j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Model.FactorSpace d n) i)).analyticAt p
    exact (Complex.ofRealCLM.analyticAt _).comp ht

private theorem transfer {A : Tensor n ℝ} {a : Fin 3 → Tensor n ℝ}
    (h : SmoothIdentifiable n 3 A) (ha : Decomposition A a) : RegularDecomposition a := by
  obtain ⟨_,hu,b,hb,hr⟩ := h
  obtain ⟨σ,hσ⟩ := hu b a hb ha
  intro v hv hs i
  have hz := hr (v ∘ σ) (fun j => by rw [hσ j]; exact hv (σ j))
    ((Equiv.sum_comp σ v).trans hs)
  simpa using hz (σ.symm i)

/-- A continuous nonzero component in a universal tangent relation
rules out a generically unique rank-three decomposition. -/
theorem defect (hd : 0 < d) (hn : ∀ j, 0 < n j)
    (v : Factors n → Factors n) (i : Fin 3) (q : Entry n) (g : Factors n)
    (hs : ∀ p : Factors n, (∑ l : Fin 3, OuterVariation (p l) (v p l)) = 0)
    (hc : Continuous (fun p : Factors n => OuterVariation (p i) (v p i) q))
    (hg : ∀ l, Outer (g l) ≠ 0)
    (hv : OuterVariation (g i) (v g i) q ≠ 0) : ¬ GenericComplexIdentifiable n 3 := by
  intro hgen
  obtain ⟨P,hP,_,hgood,hcharts⟩ :=
    AlgebraicLocus.generic_smooth_regular_good_polynomial hd hn (by decide : 2 ≤ 3)
      (Model.generic_iff.mp hgen)
  have he : evaluation P =ᶠ[𝓝 g] fun _ => 0 := by
    have hnon : ∀ᶠ p : Factors n in 𝓝 g, ∀ l, Outer (p l) ≠ 0 := by
      rw [Filter.eventually_all]
      intro l
      have ht : Continuous (fun p : Factors n => Outer (p l)) :=
        (continuous_iff_continuousAt.mpr (fun u : Model.FactorSpace d n =>
          (Model.hasFDerivAt_pureTensor u).continuousAt)).comp (continuous_apply l)
      exact ht.continuousAt.eventually_ne (hg l)
    filter_upwards [hnon,hc.continuousAt.eventually_ne hv] with p hp hne
    by_contra h
    have hdec : Decomposition (total p) (fun l => Outer (p l)) :=
      ⟨fun l => ⟨hp l,p l,rfl⟩,rfl⟩
    have hid := hgood (total p) h ⟨_,(Model.decomposes_iff _ _).mp hdec⟩
    have hsm := Model.smoothRegular_subset_intrinsic ⟨0,hd⟩ (hcharts ⟨h,hid⟩)
    have hh := transfer hsm hdec (fun l => OuterVariation (p l) (v p l))
      (fun l => ⟨p l,v p l,rfl,rfl⟩) (hs p) i
    exact hne (congrArg (fun z : Tensor n ℝ => z q) hh)
  have hz := (analytic_eval P).eq_of_eventuallyEq (fun _ _ => analyticAt_const) he
  obtain ⟨A,a,ha,hA⟩ := AlgebraicLocus.exists_real_decomposition_good hd
    (fun (_ : Fin 3) j => ⟨0,hn j⟩) P hP
  have hdA := (Model.decomposes_iff A a).mpr ha
  choose p hp using fun l => (hdA.1 l).2
  have htotal : total p = A := by
    unfold total
    simp_rw [← hp]
    exact hdA.2
  apply hA
  rw [← htotal]
  exact congrFun hz p

end TR05
