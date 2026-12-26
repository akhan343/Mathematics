module
public import SP03.SymTracePlace

/-! Two degree-twelve homogeneous Macaulay tests suffice for the projective
exclusion. They use the same marked 32-variable chart as the affine proof.
The two systems share their linear trace and the leading quadrics in both
orientations. Only the last quadratic and quartic depend on the test. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Macaulay
open Matrix MvPolynomial Module PrimeFiber PrimeLift
open Series.Gauge.Plane.Pole Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 360000
variable {K L : Type} [Field K] [Field L]

abbrev Index := (Bool × Entry 4) ⊕ Option Bool

def degree : Index → ℕ
  | .inl _ => 2
  | .inr none => 1
  | .inr (some false) => 2
  | .inr (some true) => 4

section
variable {R S : Type} [CommRing R] [CommRing S]

/-- The two mixed traces for the polar test, or the ordinary even traces
for the nilpotent test. -/
def leading (D Y : Mat 4 R) (polar : Bool) : Index → R
  | .inl (b,i) => quadratic (if b then Yᵀ else Y) i.1 i.2
  | .inr none => (Y * Dᵀ).trace
  | .inr (some high) =>
    let B := Y * Dᵀ
    let C := if polar then J₀ 4 R * Y * J₀ 4 R * Dᵀ else B
    (C * B^(if high then 3 else 1 : ℕ)).trace

theorem map_quad (f : R →+* S) (Y : Mat 4 R) :
    f.mapMatrix (quadratic Y) = quadratic (f.mapMatrix Y) := by
  have j : f.mapMatrix (-Matrix.J (Fin 4) R) = -Matrix.J (Fin 4) S := map_j f
  simp only [quadratic,map_sub,map_add,map_mul,map_tr,j]

theorem map_leading (f : R →+* S) (D Y : Mat 4 R) (polar : Bool) (i : Index) :
    f (leading D Y polar i) =
      leading (f.mapMatrix D) (f.mapMatrix Y) polar i := by
  rcases i with ⟨b,i⟩|(_|high)
  · change f.mapMatrix (quadratic (if b then Yᵀ else Y)) i.1 i.2 = _
    rw [map_quad,leading]
    cases b <;> rfl
  · rw [leading,TracePole.map_trace,map_mul,map_tr,leading]
  · cases polar <;>
      simp only [leading,Bool.false_eq_true,ite_false,ite_true,TracePole.map_trace,
        map_pow,map_tr,map_j,map_mul]
end

theorem zero_quad {Y : Mat 4 K} (h : Side Y) : quadratic Y = 0 := by
  change Yᵀ * J₀ 4 K * Y - (Yᵀ * Y * J₀ 4 K + (Yᵀ * Y * J₀ 4 K)ᵀ) = 0
  rw [h.1,transpose_mul,jtr,transpose_mul,transpose_transpose,neg_mul,h.2,
    add_neg_cancel,sub_self]

theorem vanish {D Y : Mat 4 K} (l : Side Y) (r : Side Yᵀ) (m : Moments D Y) :
    ∃ polar, ∀ i, leading D Y polar i = 0 := by
  have common (polar : Bool) (i : Bool × Entry 4) : leading D Y polar (.inl i) = 0 := by
    rcases i with ⟨b,i⟩
    cases b <;> simp [leading,zero_quad l,zero_quad r]
  obtain ⟨z,h|h⟩ := m
  · refine ⟨false,?_⟩
    rintro (i|(_|(_|_)))
    · exact common _ _
    · exact z
    · simpa only [leading,Bool.false_eq_true,ite_false,← pow_succ'] using h.1
    · simpa only [leading,Bool.false_eq_true,ite_false,ite_true,← pow_succ'] using h.2
  · refine ⟨true,?_⟩
    rintro (i|(_|(_|_)))
    · exact common _ _
    · exact z
    · simpa only [leading,Bool.false_eq_true,ite_false,ite_true,pow_one] using h.1
    · exact h.2

variable {D : Mat 4 K} (c : Chart D)

abbrev Small (K : Type) [Field K] := Chart.Small 4 K

def generator (polar : Bool) (i : Index) : Small K :=
  c.shrink (leading (constMat D) (generic 4 K) polar i)

abbrev RowIndex := (i : Index) × (Fin (12 - degree i) → Reduced 4)

def rows (polar : Bool) (r : RowIndex) : Small K :=
  (∏ j, X (r.2 j)) * generator c polar r.1

/-- Only 32 distinguished columns need to be in the row span. -/
def Spans (polar : Bool) : Prop :=
  ∀ i, (X i : Small K)^12 ∈ Submodule.span K (Set.range (rows c polar))

/-- Orbit orthogonality makes the 32-coordinate compression lossless
for this evaluation, even in an arbitrary extension of the base field. -/
theorem recover (f : K →+* L) {Y : Mat 4 L} (h : Orbit (f.mapMatrix D) Y)
    (p : PrimeFiber.Pol 4 K) :
    eval₂Hom f (PrimeFiber.entries Y) (c.expand (c.shrink p)) =
    eval₂Hom f (PrimeFiber.entries Y) p := by
  let e := eval₂Hom f (PrimeFiber.entries Y)
  have k : (e.comp c.expand.toRingHom).comp c.shrink.toRingHom = e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change e (c.expand (c.shrink (C a))) = e (C a)
      rw [show c.shrink (C a) = C a from c.shrink.commutes a,
        show c.expand (C a) = C a from c.expand.commutes a]
    rintro ⟨i,j⟩
    change e (c.expand (c.shrink (X (i,j)))) = e (X (i,j))
    rw [show c.shrink (X (i,j)) = _ from aeval_X _ _,Chart.expand_line]
    let V : Mat 4 K := Matrix.single i j 1
    have r : c.sectionMap (c.project V) - V ∈ (Compress.move D).range := by
      rw [← c.kernel,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,c.right,
        LinearMap.id_apply,sub_self]
    obtain ⟨g,w⟩ := r
    have a := action_rules f g.1
    have b := action_rules f g.2
    have s := (h _ a.1 a.2).1
    have t := (h _ b.1 b.2).2
    have q : e (Compress.form 4 K (Compress.move D g)) = 0 := by
      rw [form_as_trace,TracePole.map_trace,map_mul,map_tr]
      unfold e
      rw [sub_generic,sub_const]
      change (Yᵀ * f.mapMatrix (Compress.action g.1 * D + D * Compress.action g.2)).trace = 0
      rw [map_add,map_mul,map_mul,Matrix.mul_add,trace_add,s,t,add_zero]
    rw [w,map_sub,map_sub,show Compress.form 4 K V = X (i,j) from form_single i j] at q
    exact sub_eq_zero.mp q
  exact DFunLike.congr_fun k p

theorem eliminate (f : K →+* L) {Y : Mat 4 L} (h : Orbit (f.mapMatrix D) Y)
    {polar : Bool} (s : Spans c polar)
    (g : ∀ i, leading (f.mapMatrix D) Y polar i = 0) : Y = 0 := by
  let e := eval₂Hom f (PrimeFiber.entries Y)
  let v := e.comp c.expand.toRingHom
  have van (i : Index) : v (generator c polar i) = 0 := by
    change eval₂Hom f (PrimeFiber.entries Y) (c.expand (c.shrink _)) = 0
    rw [recover c f h,map_leading,sub_generic,sub_const]
    exact g i
  have z (i : Reduced 4) : v (X i) = 0 := by
    have u : v ((X i : Small K)^12) = 0 := by
      refine Submodule.span_induction (p:=fun q _ => v q = 0) ?_ (map_zero _) ?_ ?_ (s i)
      · rintro _ ⟨j,rfl⟩
        rw [rows,map_mul,van,mul_zero]
      · intro x y _ _ a b
        rw [map_add,a,b,add_zero]
      · intro a x _ b
        rw [MvPolynomial.smul_eq_C_mul,map_mul,b,mul_zero]
    rw [map_pow] at u
    exact eq_zero_of_pow_eq_zero u
  ext i j
  have d : v (c.shrink (X (i,j))) = 0 := by
    rw [Chart.shrink,aeval_X]
    simp only [Chart.line,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
      MvPolynomial.smul_eq_C_mul,map_mul,z,mul_zero,Finset.sum_const_zero]
  change eval₂Hom f (PrimeFiber.entries Y) (c.expand (c.shrink (X (i,j)))) = 0 at d
  rw [recover c f h,eval₂Hom_X'] at d
  exact d

theorem exclusion (f : K →+* L) (nil : Spans c false) (polar : Spans c true) :
    Exclusion (f.mapMatrix D) := by
  intro Y l r h m
  obtain ⟨b,g⟩ := vanish l r m
  cases b
  · exact eliminate c f h nil g
  · exact eliminate c f h polar g

open SymmetricCut.Compressed

theorem marked_exclusion (nil : Spans Marked.chart false) (polar : Spans Marked.chart true) :
    Exclusion marked := by
  have h := exclusion Marked.chart (residueHom 1009) nil polar
  rw [map_data] at h
  exact h

theorem bound (law : Law marked) (nil : Spans Marked.chart false) (polar : Spans Marked.chart true)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (affine : SymRank.Inputs Marked.chart) {x : Params} (a : AlgebraicIndependent ℚ x) :
    finrank ℂ (joint x) ≤ 3652 :=
  TracePole.bound law (marked_exclusion nil polar) base affine a

theorem finish (law : Law marked) (nil : Spans Marked.chart false) (polar : Spans Marked.chart true)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (affine : SymRank.Inputs Marked.chart) : GenericCount 4 31392 :=
  TracePole.finish law (marked_exclusion nil polar) base affine

#print axioms marked_exclusion
#print axioms bound
#print axioms finish
end SP03.SymmetricCut.Place.TracePole.Macaulay
end
