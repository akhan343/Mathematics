module
public import SP03.OrbitSparse

/-! The linear forms from the orbit lie in the ideal itself. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber MvPolynomial Module
variable {m : ℕ} {K : Type} [Field K]

def form (m : ℕ) (K : Type) [Field K] : Mat m K →ₗ[K] PrimeFiber.Pol m K where
  toFun V := ∑ j, ∑ i, V i j • (X (i,j) : PrimeFiber.Pol m K)
  map_add' V W := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c V := by simp [Finset.smul_sum,smul_smul]

theorem form_single (i j : Idx m) : form m K (Matrix.single i j 1)=X (i,j) := by
  simp [form,Matrix.single_apply,ite_smul,ite_and,-Fintype.sum_sum_type]

theorem form_as_trace (V : Mat m K) :
    form m K V=((PrimeFiber.generic m K)ᵀ*constMat V).trace := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,trace,diag_apply,Matrix.mul_apply,
    transpose_apply,PrimeFiber.generic,Matrix.of_apply,constMat,RingHom.mapMatrix_apply,
    Matrix.map_apply,MvPolynomial.smul_eq_C_mul]
  simp [mul_comm]

theorem action_rules {S : Type} [CommRing S] (f : K →+* S) (A : Block m K) :
    (f.mapMatrix (action A))ᵀ= -f.mapMatrix (action A) ∧
    J₀ m S*f.mapMatrix (action A)=f.mapMatrix (action A)*J₀ m S := by
  have r := congrArg f.mapMatrix (action_comm A)
  have j : f.mapMatrix (J₀ m K)=J₀ m S := by
    rw [J₀,J₀,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  rw [map_mul,map_mul,j] at r
  exact ⟨(congrArg f.mapMatrix (action_skew A)).trans (map_neg _ _),r⟩

theorem form_member [CharZero K] (U : Mat m K) (p : Gen m K) :
    form m K (move U p) ∈ PrimeFiber.ideal U := by
  let q := Ideal.Quotient.mk (PrimeFiber.ideal U)
  let f := q.comp C
  let Y := q.mapMatrix (PrimeFiber.generic m K)
  have r : eqs (f.mapMatrix U) Y=0 := by
    change eqs (q.mapMatrix (constMat U)) (q.mapMatrix (PrimeFiber.generic m K))=0
    rw [← eqs_map]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,j),rfl⟩)
  have two : IsUnit (2 : AlgebraAt U) := by
    simpa only [one_add_one_eq_two] using (show IsUnit (1+1:AlgebraAt U) by
      rw [← map_one f,← map_add,one_add_one_eq_two]; exact (isUnit_iff_ne_zero.mpr (two_ne_zero (α:=K))).map f)
  have a := (action_rules f p.1)
  have b := (action_rules f p.2)
  have e := (normal_pair two r a.1 a.2).1
  have g := (normal_pair two r b.1 b.2).2
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [form_as_trace]
  change q _=_
  have mt (Z : Mat m (PrimeFiber.Pol m K)) : q Z.trace=(q.mapMatrix Z).trace := by
    simp [trace,RingHom.mapMatrix_apply]
  rw [mt,map_mul]
  change (Yᵀ * f.mapMatrix (action p.1*U+U*action p.2)).trace=0
  rw [map_add,map_mul,map_mul,Matrix.mul_add,trace_add,e,g,add_zero]

abbrev Reduced (m : ℕ) := Fin (2*m*m)

structure Chart (U : Mat m K) where
  project : Mat m K →ₗ[K] (Reduced m → K)
  sectionMap : (Reduced m → K) →ₗ[K] Mat m K
  right : project.comp sectionMap=LinearMap.id
  kernel : project.ker=(move U).range

theorem chart_exists (U : Mat m K) (b : Function.Injective (move U)) : Nonempty (Chart U) := by
  let W := (move U).range
  have t := W.finrank_quotient_add_finrank
  have d : finrank K W=2*m*m := by
    rw [LinearMap.finrank_range_of_inj b]
    simp [Gen,Block,finrank_prod,Module.finrank_matrix]
    ring
  have e : finrank K (Mat m K)=4*m*m := by
    simp [Mat,Idx,Module.finrank_matrix]
    ring
  rw [d,e] at t
  have k : finrank K (Mat m K ⧸ W)=2*m*m := by
    rw [show 4*m*m=2*m*m+2*m*m by ring] at t
    exact Nat.add_right_cancel t
  let l := (Module.finBasisOfFinrankEq _ _ k).equivFun
  let P := l.toLinearMap.comp W.mkQ
  have s : Function.Surjective P := l.surjective.comp W.mkQ_surjective
  obtain ⟨g,h⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  refine ⟨P,g,h,?_⟩
  ext x
  change l (W.mkQ x)=0 ↔ x∈W
  rw [map_eq_zero_iff l l.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem sparse_chart (m : ℕ) : Nonempty (Chart (sparse m)) := chart_exists _ (move_inj _)

end SP03.Series.Gauge.Plane.Pole.Compress
end
