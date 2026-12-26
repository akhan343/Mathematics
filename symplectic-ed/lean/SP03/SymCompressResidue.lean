module
public import SP03.SymCompressField
public import SP03.RecycleRows

/-! A finite list of 32-variable reductions yields the affine projected bound
over the residue field, including at nonreduced special fibers. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Residue
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place Window

set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {x : Label → K} (c : Chart (data x)) {n : ℕ}
abbrev S (K : Type) [Field K] := Chart.Small 4 K

/-- The trace calculation of OrbitIdeal needs only invertibility of two. -/
theorem form_zero (two : IsUnit (2:K)) (U : Mat 4 K) (p : Gen 4 K) :
    cls U (Compress.form 4 K (Compress.move U p)) = 0 := by
  let q := (cls U).toRingHom
  let f := algebraMap K (AlgebraAt U)
  have unit : IsUnit (2:AlgebraAt U) := by simpa only [map_ofNat] using two.map f
  have a := action_rules f p.1
  have b := action_rules f p.2
  have e := (normal_pair unit (point U) a.1 a.2).1
  have g := (normal_pair unit (point U) b.1 b.2).2
  rw [form_as_trace]
  change q _=_
  have mt (Z : Mat 4 (Place.polys K)) : q Z.trace=(q.mapMatrix Z).trace := by
    simp [trace,RingHom.mapMatrix_apply]
  rw [mt,map_mul]
  change ((matrix U)ᵀ * f.mapMatrix (Compress.action p.1 * U + U * Compress.action p.2)).trace = 0
  rw [map_add,map_mul,map_mul,Matrix.mul_add,trace_add,e,g,add_zero]

def read : S K →ₐ[K] AlgebraAt (data x) := (cls (data x)).comp c.expand

theorem read_shrink (two : IsUnit (2:K)) (p : Place.polys K) :
    read c (c.shrink p) = cls (data x) p := by
  have a : (read c).comp c.shrink = cls (data x) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    rw [AlgHom.comp_apply,read,AlgHom.comp_apply,
      show c.shrink (X (i,j)) = _ from aeval_X _ _,Chart.expand_line]
    let V : Mat 4 K := Matrix.single i j 1
    have r : c.sectionMap (c.project V) - V ∈ (Compress.move (data x)).range := by
      rw [← c.kernel,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,c.right,
        LinearMap.id_apply,sub_self]
    obtain ⟨g,w⟩ := r
    have t := form_zero two (data x) g
    rw [w,map_sub,map_sub,show Compress.form 4 K V = X (i,j) from form_single i j] at t
    exact sub_eq_zero.mp t
  exact DFunLike.congr_fun a p

def quad : Bool × Entry 4 → S K
  | (false,i) => c.rows i
  | (true,i) => c.shrink (Place.tr K (equations (data x) i))

theorem quad_zero (two : IsUnit (2:K)) :
    relations (quad c) ≤ LinearMap.ker (read c).toLinearMap := by
  have h : Ideal.span (Set.range (quad c)) ≤ RingHom.ker (read c) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨v,i⟩,rfl⟩
    have k : equations (data x) i ∈ PrimeFiber.ideal (data x) := Ideal.subset_span ⟨i,rfl⟩
    change read c _ = 0
    cases v
    · rw [quad,Chart.rows,read_shrink c two]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr k
    rw [quad,read_shrink c two]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (tr_stable two k)
  exact fun _ h' => h h'

def project : S K →ₗ[K] S K :=
  c.shrink.toLinearMap.comp ((Place.cut K).comp c.expand.toLinearMap)

theorem project_read (two : IsUnit (2:K)) (p : S K) :
    read c (project c p) = cls (data x) (Place.cut K (c.expand p)) :=
  read_shrink c two _

theorem project_zero (two : IsUnit (2:K)) {q : S K} (h : read c q = 0) :
    read c (project c q) = 0 := by
  rw [project_read c two]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (cut_stable two (Ideal.Quotient.eq_zero_iff_mem.mp h))

theorem project_shrink (two : IsUnit (2:K)) (p : Place.polys K) :
    read c (project c (c.shrink p)) = cls (data x) (Place.cut K p) := by
  have e : c.expand (c.shrink p) - p ∈ PrimeFiber.ideal (data x) :=
    Ideal.Quotient.eq.mp (read_shrink c two _)
  have t := cut_stable two e
  rw [map_sub] at t
  rw [project_read c two]
  exact Ideal.Quotient.eq.mpr t

theorem reduction {α : Type} {b : α → S K} {R : Space (Reduced 4) K}
    (z : R ≤ LinearMap.ker (read c).toLinearMap) {p : S K}
    (h : p ∈ Submodule.span K (Set.range b) ⊔ R) :
    read c p ∈ Submodule.span K (Set.range fun i => read c (b i)) := by
  obtain ⟨q,k,r,v,t⟩ := Submodule.mem_sup.mp h
  rw [← t,map_add,show read c r = 0 from z v,add_zero]
  have g : Submodule.span K (Set.range b) ≤
      (Submodule.span K (Set.range fun i => read c (b i))).comap (read c).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i,rfl⟩
  exact g k

/-- The list b need neither be independent nor consist of monomials. It
covers the entire special algebra by closure under multiplication. Only
the projected list needs to admit n representatives. -/
theorem finite_test (two : IsUnit (2:K)) {α : Type} [Fintype α] (b : α → S K)
    (w : Fin n → S K) {R : Space (Reduced 4) K}
    (z : R ≤ LinearMap.ker (read c).toLinearMap)
    (one : (1 : S K) ∈ Submodule.span K (Set.range b) ⊔ R)
    (step : ∀ i j, X i * b j ∈ Submodule.span K (Set.range b) ⊔ R)
    (proj : ∀ j, project c (b j) ∈ Submodule.span K (Set.range w) ⊔ R) :
    RankAtMost (data x) n := by
  let B := Submodule.span K (Set.range fun i => read c (b i))
  let W := Submodule.span K (Set.range fun i => read c (w i))
  have all (p : S K) : read c p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have u := reduction c z one
      rw [show C a = a • (1:S K) by rw [MvPolynomial.smul_eq_C_mul,mul_one],map_smul]
      exact B.smul_mem a u
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i h =>
      have v : B ≤ B.comap (LinearMap.mulLeft K (read c (X i))) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change read c (X i) * read c (b j) ∈ B
        rw [← map_mul]
        exact reduction c z (step i j)
      rw [mul_comm,map_mul]
      exact v h
  refine ⟨fun i => c.expand (w i),fun p => ?_⟩
  have g := all (c.shrink p)
  unfold B at g
  rw [Submodule.mem_span_range_iff_exists_fun] at g
  obtain ⟨a,ha⟩ := g
  let q := ∑ i, a i • b i
  have t : read c (c.shrink p - q) = 0 := by
    simp only [q,map_sub,map_sum,map_smul,ha,sub_self]
  have e := project_zero c two t
  rw [map_sub,map_sub,project_shrink c two] at e
  rw [sub_eq_zero.mp e]
  change read c (project c q) ∈ W
  simp only [q,map_sum,map_smul]
  exact W.sum_mem fun i _ => W.smul_mem _ (reduction c z (proj i))

theorem recycled_test (two : IsUnit (2:K)) {α : Type} [Fintype α] (b : α → S K)
    (w : Fin n → S K) (s h : ℕ)
    (one : (1 : S K) ∈ Submodule.span K (Set.range b) ⊔ recycle (quad c) s h)
    (step : ∀ i j, X i * b j ∈ Submodule.span K (Set.range b) ⊔ recycle (quad c) s h)
    (proj : ∀ j, project c (b j) ∈ Submodule.span K (Set.range w) ⊔ recycle (quad c) s h) :
    RankAtMost (data x) n :=
  finite_test c two b w ((recycle_valid _ _ _).trans (quad_zero c two)) one step proj

#print axioms finite_test
#print axioms recycled_test

end SP03.SymmetricCut.Compressed.Residue
end
