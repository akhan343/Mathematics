module
public import SP03.SymmetricCutRank
public import SP03.SymmetricCutDouble

/-! Completeness of the finite rank criterion, with the same multiplier cutoff in both ranks. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module Window
variable {x : Params} {d h : ℕ}

theorem eventually_caught (x : Params) (d : ℕ) :
    ∃ h₀, ∀ h ≥ h₀, probes x d ⊓ relations (equations (data x)) ≤ multiples x h := by
  have fg : (probes x d ⊓ relations (equations (data x))).FG :=
    (Module.Finite.iff_fg.mp (finiteProbes x d)).of_le inf_le_left
  obtain ⟨h₀,s⟩ := Window.truncate (f:=rows (equations (data x))) (increasing _) fg
    (by rw [rows_all]; exact inf_le_right)
  refine ⟨h₀,fun h k p hp => ?_⟩
  obtain ⟨q,_,e⟩ := hp.1
  have v : project x p ∈ multiples x h := ⟨p,increasing _ k (s hp),rfl⟩
  rw [← e,project_twice,e] at v
  simpa only [inv_smul_smul₀ (by norm_num : (8:ℂ) ≠ 0)] using
    (multiples x h).smul_mem (8:ℂ)⁻¹ v

theorem score_exact (a : AlgebraicIndependent ℚ x)
    (b : probes x d ⊓ relations (equations (data x)) ≤ multiples x h) :
    score x d h = finrank ℂ (jointAt x d) := by
  let := (length a).1
  obtain ⟨C,t,u,r⟩ := piece (probes x d) (relations (equations (data x)))
  have z : Disjoint C (multiples x h) := u.mono_right
    (fun _ k => Ideal.Quotient.eq_zero_iff_mem.mp (annihilate k))
  have v : probes x d ≤ C ⊔ multiples x h := r.ge.trans (sup_le_sup le_rfl b)
  have w : score x d h = finrank ℂ C := of_span t z v
  apply le_antisymm _ (score_bound a d h)
  rw [w]
  let f := ((Q x).toLinearMap.comp C.subtype).codRestrict (jointAt x d)
    (fun p => (image x d).le ⟨p.val,t p.property,rfl⟩)
  have j : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have g : Q x p.val = 0 := congrArg Subtype.val hp
    exact Subtype.ext (Submodule.disjoint_def.mp u p.val p.property
      (Ideal.Quotient.eq_zero_iff_mem.mp g))
  exact LinearMap.finrank_le_finrank_of_injective j

theorem eventually_exact (a : AlgebraicIndependent ℚ x) (d : ℕ) :
    ∃ h₀, ∀ h ≥ h₀, score x d h = finrank ℂ (jointAt x d) := by
  obtain ⟨h₀,b⟩ := eventually_caught x d
  exact ⟨h₀,fun _ k => score_exact a (b _ k)⟩

theorem terminates (a : AlgebraicIndependent ℚ x) :
    ∃ d₀, ∀ d ≥ d₀, ∃ h₀, ∀ h ≥ h₀, score x d h = finrank ℂ (joint x) := by
  let := (length a).1
  have j : joint x ≤ ⨆ n, through x n := by
    intro y _
    obtain ⟨p,e⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n,h⟩ := exhaustive (Submodule.span ℂ {(1 : Pol4)}) p
      (Submodule.subset_span (Set.mem_singleton 1))
    rw [mul_one] at h
    exact le_iSup (through x) n ⟨p,h,e⟩
  obtain ⟨d₀,v⟩ := Window.truncate (increasing_through x) (Module.Finite.iff_fg.mp inferInstance) j
  refine ⟨d₀,fun d b => ?_⟩
  have k : jointAt x d = joint x := inf_eq_right.mpr (v.trans (increasing_through x b))
  exact k ▸ eventually_exact a d

theorem finite_iff (a : AlgebraicIndependent ℚ x) :
    GenericCount 4 31392 ↔ ∃ d h, score x (d+2) h = 3652 ∧ score x d h = 3652 := by
  constructor
  · intro e
    have u := le_antisymm ((exact_iff_joint a).mp e) (lower a)
    obtain ⟨d,g⟩ := terminates a
    obtain ⟨l,h⟩ := g d le_rfl
    obtain ⟨m,k⟩ := g (d+2) (by omega)
    exact ⟨d,max l m,(k _ (le_max_right _ _)).trans u,(h _ (le_max_left _ _)).trans u⟩
  rintro ⟨d,h,k,b⟩
  exact short_test a (k.trans b.symm) b.le

theorem single_iff (a : AlgebraicIndependent ℚ x) :
    GenericCount 4 31392 ↔ ∃ h, score x 7306 h ≤ 3652 := by
  constructor
  · intro e
    obtain ⟨h,s⟩ := eventually_exact a 7306
    exact ⟨h,(s _ le_rfl).le.trans ((single_bound a 3652).mp ((exact_iff_joint a).mp e))⟩
  rintro ⟨h,b⟩
  exact one_test a b

#print axioms terminates
#print axioms finite_iff
#print axioms single_iff

end SP03.SymmetricCut
end
