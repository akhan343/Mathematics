module
public import SP03.DiagLossProximity

/-! Every escaping solution persists, to prescribed finite precision, after perturbing the incidence to independent data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

variable {g : F ≃+* ℂ}

theorem bad_parameters {W : ℂ → ComplexMat m} (h : PolyMat W)
    (a : AlgebraicIndependent ℚ (flat (W 1))) :
    {t : ℂ | ¬ AlgebraicIndependent ℚ (flat (W t))}.Countable := by
  have p (i : Entry m) : PolyFn fun t => flat (W (1-t)) i := by
    obtain ⟨q,e⟩ := h i.1 i.2
    exact ⟨q.comp (1-Polynomial.X),fun t => by
      rw [Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
      exact e (1-t)⟩
  have u := dependent_countable (u:= fun t => flat (W (1-t))) p (by simpa using a)
  have j : Function.Injective (fun t : ℂ => 1-t) := fun _ _ e => sub_right_inj.mp e
  apply (u.preimage j).mono
  intro t v
  change ¬ AlgebraicIndependent ℚ (flat (W (1-(1-t))))
  rwa [sub_sub_cancel]

theorem perturb (g : F ≃+* ℂ) (r : ℚ) (c : critical U Z) :
    ∃ W Y : Mat m F, critical W Y ∧ AlgebraicIndependent ℚ (flat (g.mapMatrix W)) ∧
      low r (W-U) ∧ low r (Y-Z) := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨e⟩ := independent_count a
  have p : critical V (e.symm ⟨0,(degree_bounds m).1⟩).val :=
    (e.symm ⟨0,(degree_bounds m).1⟩).property
  obtain ⟨W,Y,u,v,h₀,h₁,l,_,k⟩ := incidence_path ((Series.transport g U Z).mp c) p
  obtain ⟨b,s⟩ := approach_mat g r u
  obtain ⟨d,w⟩ := approach_mat g r v
  obtain ⟨t,o,q⟩ := small_parameter g (max b d) (bad_parameters u (by rwa [h₁]))
  have y (X : Mat m F) : g.symm.mapMatrix (g.mapMatrix X) = X :=
    Matrix.ext fun i j => g.symm_apply_apply _
  have z (X : ComplexMat m) : g.mapMatrix (g.symm.mapMatrix X) = X :=
    Matrix.ext fun i j => g.apply_symm_apply _
  refine ⟨g.symm.mapMatrix (W t),g.symm.mapMatrix (Y t),
    (Series.transport g.symm _ _).mp (k t),?_,?_,?_⟩
  · rw [z]
    exact not_not.mp q
  · simpa only [h₀,y] using s t (o.weaken (le_max_left _ _))
  · simpa only [l,y] using w t (o.weaken (le_max_right _ _))

theorem generic_pole (g : F ≃+* ℂ) (c : critical U Z) (h : over D U) (b : ¬low 0 Z) :
    ∃ W Y : Mat m F, critical W Y ∧ AlgebraicIndependent ℚ (flat (g.mapMatrix W)) ∧
      over D W ∧ ¬low 0 Y := by
  obtain ⟨W,Y,u,a,v,k⟩ := perturb g 1 c
  rw [low_iff] at v k b
  simp only [part_sub,sub_eq_zero] at v k
  refine ⟨W,Y,u,a,⟨low_iff.mpr (fun r l => ?_), (v 0 one_pos).trans h.2⟩,fun z => b ?_⟩
  · exact (v r (l.trans one_pos)).trans (low_iff.mp h.1 r l)
  intro r l
  rw [← k r (l.trans one_pos),low_iff.mp z r l]

end SP03.Series.DiagonalLoss
end
