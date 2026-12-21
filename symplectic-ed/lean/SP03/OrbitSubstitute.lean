module
public import SP03.OrbitIdeal

/-! Project the linear forms and use a section to recover the free variables. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber MvPolynomial Module
variable {m : ℕ} {K : Type} [Field K]

namespace Chart
variable {U : Mat m K} (c : Chart U)

abbrev Small (m : ℕ) (K : Type) [Field K] := MvPolynomial (Reduced m) K

def line (m : ℕ) (K : Type) [Field K] : (Reduced m → K) →ₗ[K] Small m K where
  toFun v := ∑ i, v i • (X i : Small m K)
  map_add' V W := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a V := by simp [Finset.smul_sum,smul_smul]

theorem line_single (i : Reduced m) : line m K (Pi.single i 1) = X i := by
  simp [line,Pi.single_apply,ite_smul]

def shrink : PrimeFiber.Pol m K →ₐ[K] Small m K :=
  aeval (fun i : Entry m => line m K (c.project (Matrix.single i.1 i.2 1)))

def expand : Small m K →ₐ[K] PrimeFiber.Pol m K :=
  aeval (fun i => form m K (c.sectionMap (Pi.single i 1)))

theorem shrink_form (V : Mat m K) : c.shrink (form m K V)=line m K (c.project V) := by
  have sum (v : Mat m K) :
      (∑ j, ∑ i, v i j • (Matrix.single i j (1:K)))=v := by
    rw [Finset.sum_comm]
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using (matrix_eq_sum_single v).symm
  change c.shrink (∑ j, ∑ i, V i j • (X (i,j) : PrimeFiber.Pol m K))=_
  conv_rhs => rw [← sum V]
  simp only [shrink,map_sum,map_smul,aeval_X]

theorem expand_line (v : Reduced m → K) : c.expand (line m K v)=form m K (c.sectionMap v) := by
  have sum : (∑ i, v i • (Pi.single i (1:K)))=v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  change c.expand (∑ i, v i • (X i : Small m K))=_
  conv_rhs => rw [← sum]
  simp only [expand,map_sum,map_smul,aeval_X]

theorem shrink_expand (p : Small m K) : c.shrink (c.expand p)=p := by
  have a : c.shrink.comp c.expand=AlgHom.id K (Small m K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,expand,aeval_X,shrink_form,← LinearMap.comp_apply c.project,c.right,
      LinearMap.id_apply,line_single,AlgHom.id_apply]
  exact DFunLike.congr_fun a p

def q (U : Mat m K) : PrimeFiber.Pol m K →ₐ[K] AlgebraAt U :=
  Ideal.Quotient.mkₐ K (PrimeFiber.ideal U)

theorem expand_shrink [CharZero K] (p : PrimeFiber.Pol m K) :
    q U (c.expand (c.shrink p))=q U p := by
  have a : ((q U).comp c.expand).comp c.shrink=q U := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    rw [AlgHom.comp_apply,AlgHom.comp_apply,shrink,aeval_X,expand_line]
    let V : Mat m K := Matrix.single i j 1
    have r : c.sectionMap (c.project V) - V ∈ (move U).range := by
      rw [← c.kernel,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,c.right,
        LinearMap.id_apply,sub_self]
    obtain ⟨g,w⟩ := r
    have t := form_member U g
    rw [w,map_sub,show form m K V=X (i,j) from form_single i j] at t
    exact Ideal.Quotient.eq.mpr t
  exact DFunLike.congr_fun a p

def rows (i : Entry m) := c.shrink (PrimeFiber.equations U i)
def reducedIdeal := Ideal.span (Set.range c.rows)
abbrev RingOf := Small m K ⧸ c.reducedIdeal

theorem ideal_shrink (p : PrimeFiber.Pol m K) (h : p∈PrimeFiber.ideal U) :
    c.shrink p ∈ c.reducedIdeal := by
  have e : Ideal.map c.shrink (PrimeFiber.ideal U)=c.reducedIdeal := by
    rw [PrimeFiber.ideal,Ideal.map_span,← Set.range_comp]
    rfl
  rw [← e]
  exact Ideal.mem_map_of_mem _ h

theorem ideal_expand [CharZero K] (p : Small m K) (h : p∈c.reducedIdeal) :
    q U (c.expand p)=0 := by
  suffices c.reducedIdeal ≤ RingHom.ker ((q U).comp c.expand) from this h
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change q U (c.expand (c.rows i))=0
  rw [rows,expand_shrink]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

end Chart

end SP03.Series.Gauge.Plane.Pole.Compress
end
