module
public import MF25.Main
public import Mathlib.Topology.Instances.Sign
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-! One polynomial parameterization of all programs.  The exact-degree
slice is semialgebraic, so coverage is equivalent to exact evaluation
off a hypersurface.  The hypersurface is in the space of targets. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial TauCeti

namespace Universal
abbrev Poly (σ : Type) := Polynomial (MvPolynomial σ ℝ)
variable {σ τ ι : Type}

def run (v : σ → ℝ) (f : Poly σ) : ℝ[X] := f.map (MvPolynomial.eval v)

def span (p : ι → Poly σ) (v : σ → ℝ) : Space ℝ :=
  Submodule.span ℝ (Set.range fun i => run v (p i))

def lift (e : σ → τ) (p : Poly σ) : Poly τ :=
  p.map (MvPolynomial.rename e).toRingHom

theorem run_lift (p : Poly σ) (e : σ → τ) (v : τ → ℝ) :
    run v (lift e p) = run (v ∘ e) p := by
  ext i
  simp [run, lift, coeff_map, MvPolynomial.eval_rename]

def lin [Fintype ι] (p : ι → Poly σ) (e : σ → τ) (w : ι → τ) : Poly τ :=
  ∑ i, C (MvPolynomial.X (w i)) * lift e (p i)

theorem run_lin [Fintype ι] (p : ι → Poly σ) (e : σ → τ) (w : ι → τ) (v : τ → ℝ) :
    run v (lin p e w) = ∑ i, v (w i) • run (v ∘ e) (p i) := by
  change Polynomial.map _ _ = _
  simp only [lin, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_X, smul_eq_C_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (C (v (w i)) * ·) (run_lift _ _ _)

theorem lin_mem [Fintype ι] (p : ι → Poly σ) (e : σ → τ) (w : ι → τ) (v : τ → ℝ) :
    run v (lin p e w) ∈ span p (v ∘ e) :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨v ∘ w, (run_lin p e w v).symm⟩

abbrev More (σ ι : Type) := σ ⊕ (ι ⊕ ι)

def next [Fintype ι] (p : ι → Poly σ) : Option ι → Poly (More σ ι)
  | none => lin p Sum.inl (Sum.inr ∘ Sum.inl) * lin p Sum.inl (Sum.inr ∘ Sum.inr)
  | some i => lift Sum.inl (p i)

theorem span_next [Fintype ι] (p : ι → Poly σ) (v : More σ ι → ℝ) :
    span (next p) v = extend (span p (v ∘ Sum.inl))
      (run v (lin p Sum.inl (Sum.inr ∘ Sum.inl)) *
       run v (lin p Sum.inl (Sum.inr ∘ Sum.inr))) := by
  have h : Set.range (fun i => run v (next p i)) =
      insert (run v (next p none)) (Set.range fun i => run (v ∘ Sum.inl) (p i)) := by
    ext f
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨i,(run_lift _ _ _).symm⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,run_lift _ _ _⟩
  unfold span extend
  rw [h,Submodule.span_insert,sup_comm]
  simp only [next,run,Polynomial.map_mul]

theorem all_spaces (m : ℕ) :
    ∃ σ ι : Type, Finite σ ∧ Finite ι ∧ ∃ p : ι → Poly σ,
      ∀ V : Space ℝ, Reach m V ↔ ∃ v, span p v = V := by
  induction m with
  | zero =>
    let p : Bool → Poly Empty := fun b => if b then X else 1
    have hs (v) : span p v = initial ℝ := by
      have h : Set.range (fun i => run v (p i)) = {1, X} := by
        ext f
        simp [p,run]
      rw [span,h,Submodule.span_insert,initial]
    refine ⟨Empty,Bool,inferInstance,inferInstance,p,?_⟩
    intro V
    constructor
    · intro h
      cases h
      exact ⟨Empty.elim,hs _⟩
    · rintro ⟨v,rfl⟩
      rw [hs]
      exact .start
  | succ m ih =>
    obtain ⟨σ,ι,hσ,hι,p,hp⟩ := ih
    let _ := Fintype.ofFinite ι
    refine ⟨More σ ι,Option ι,inferInstance,inferInstance,next p,?_⟩
    intro V
    constructor
    · intro h
      cases h with
      | @step _ W base f g hf hg =>
        obtain ⟨v,rfl⟩ := (hp W).mp base
        obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
        obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
        refine ⟨Sum.elim v (Sum.elim a b),?_⟩
        rw [span_next,run_lin,run_lin]
        exact congrArg (extend (span p v)) (congrArg₂ (· * ·) ha hb)
    · rintro ⟨v,rfl⟩
      rw [span_next]
      exact ((hp _).mpr ⟨v ∘ Sum.inl,rfl⟩).step (lin_mem p Sum.inl _ v) (lin_mem p Sum.inl _ v)

theorem all_outputs (m : ℕ) :
    ∃ σ : Type, Finite σ ∧ ∃ p : Poly σ,
      ∀ f : ℝ[X], Can m f ↔ ∃ v, run v p = f := by
  obtain ⟨σ,ι,hσ,hι,p,hp⟩ := all_spaces m
  let _ := Fintype.ofFinite ι
  refine ⟨σ ⊕ ι,inferInstance,lin p Sum.inl Sum.inr,?_⟩
  intro f
  constructor
  · intro h
    obtain ⟨V,hV,hf⟩ := h.full
    obtain ⟨v,rfl⟩ := (hp V).mp hV
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    exact ⟨Sum.elim v c,(run_lin ..).trans hc⟩
  · rintro ⟨v,rfl⟩
    exact ⟨m,le_rfl,_,(hp _).mpr ⟨v ∘ Sum.inl,rfl⟩,lin_mem p Sum.inl _ v⟩


theorem degree_slice (p : Poly σ) (r : ℕ) :
    IsSemialgebraic {v : σ → ℝ | (run v p).degree = (r : WithBot ℕ)} := by
  have slicing : {v : σ → ℝ | (run v p).degree = (r : WithBot ℕ)} =
      {v | MvPolynomial.eval v (p.coeff r) ≠ 0} ∩
      ⋂ i ∈ Set.Ioc r p.natDegree, {v | MvPolynomial.eval v (p.coeff i) = 0} := by
    ext v
    simp only [Set.mem_inter_iff,Set.mem_iInter₂,Set.mem_Ioc,Set.mem_ofPred]
    simp_rw [← Polynomial.coeff_map]
    constructor
    · intro h
      refine ⟨coeff_ne_zero_of_eq_degree h,fun i hi => ?_⟩
      exact coeff_eq_zero_of_degree_lt (show (run v p).degree < ↑i by
        rw [h]; exact_mod_cast hi.1)
    · rintro ⟨hn,ht⟩
      refine degree_eq_of_le_of_coeff_ne_zero ?_ hn
      rw [degree_le_iff_coeff_zero]
      intro i h
      by_cases hl : i ≤ p.natDegree
      · exact ht i ⟨by exact_mod_cast h,hl⟩
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_map_le (lt_of_not_ge hl))
  rw [slicing]
  exact (isSemialgebraic_eval_ne_zero _).inter
    (IsSemialgebraic.biInter (Set.finite_Ioc _ _) fun i _ => isSemialgebraic_eval_eq_zero _)

end Universal

open Universal

theorem outputs_semialgebraic (m r : ℕ) : IsSemialgebraic (outputs m r) := by
  obtain ⟨σ,hσ,p,hp⟩ := all_outputs m
  have he : outputs m r =
      (fun (v : σ → ℝ) (i : Fin (r+1)) => MvPolynomial.eval v (p.coeff i)) ''
      {v | (run v p).degree = (r : WithBot ℕ)} := by
    ext y
    constructor
    · rintro ⟨f,hf,deg,eq⟩
      obtain ⟨v,rfl⟩ := (hp f).mp hf
      refine ⟨v,deg,funext fun i => ?_⟩
      simpa only [run,coeff_map] using eq i
    · rintro ⟨v,deg,rfl⟩
      exact ⟨run v p,(hp _).mpr ⟨v,rfl⟩,deg,fun i => coeff_map _ _⟩
  rw [he]
  exact (degree_slice p r).image_eval (fun i : Fin (r+1) => p.coeff i)

theorem covered_iff_dense (m r : ℕ) : Covered m r ↔ Dense (outputs m r) := by
  constructor
  · intro h
    have hd := (MvPolynomial.X (R := ℝ) (Fin.last r)).dense_setOf_eval_ne_zero
        (MvPolynomial.X_ne_zero _)
    have incl : {x : Vec r | MvPolynomial.eval x (MvPolynomial.X (Fin.last r)) ≠ 0} ⊆
        closure (outputs m r) := by
      intro x hx
      exact h x (by simpa using hx)
    have hc := closure_minimal incl isClosed_closure
    rw [hd.closure_eq] at hc
    exact fun x => hc (Set.mem_univ x)
  · exact fun h x _ => h x

/-- Exact evaluation succeeds outside one proper hypersurface.
The equation constrains the exceptional *unattainable* targets. -/
def GenericExact (m r : ℕ) : Prop :=
  ∃ p : Relation r, p ≠ 0 ∧ ∀ x : Vec r, MvPolynomial.eval x p ≠ 0 → x ∈ outputs m r

theorem covered_iff_genericExact (m r : ℕ) : Covered m r ↔ GenericExact m r := by
  rw [covered_iff_dense]
  constructor
  · intro h
    obtain ⟨p,hp,van⟩ := (outputs_semialgebraic m r).compl.exists_ne_zero_polynomial_of_interior_eq_empty
      (by rw [interior_compl,h.closure_eq,Set.compl_univ])
    exact ⟨p,hp,fun x hx => by_contra fun hn => hx (van x hn)⟩
  · rintro ⟨p,hp,hex⟩
    exact (p.dense_setOf_eval_ne_zero hp).mono (fun x hx => hex x hx)

theorem greatest_genericExact (m : ℕ) : IsGreatest {r | GenericExact m r} (d m) := by
  simp_rw [← covered_iff_genericExact]
  exact maximum m


open Filter Topology

def signs {r n : ℕ} (p : Fin n → Relation r) (x : Vec r) (i : Fin n) : SignType :=
  SignType.sign (MvPolynomial.eval x (p i))

def regular {r n : ℕ} (p : Fin n → Relation r) (s : Fin n → SignType) : Prop :=
  ∀ i, p i ≠ 0 → s i ≠ 0

/-- A sign description valid off a hypersurface suffices. Any sample set
hitting the regular sign vectors works, even if a sample itself lies
on the auxiliary exceptional hypersurface. -/
theorem sign_test {m r n : ℕ} {p : Fin n → Relation r} {q : Relation r}
    {g : (Fin n → SignType) → Prop} {T : Set (Vec r)} (hq : q ≠ 0)
    (desc : ∀ x, MvPolynomial.eval x q ≠ 0 → regular p (signs p x) →
        (x ∈ outputs m r ↔ g (signs p x)))
    (samples : ∀ x, regular p (signs p x) → ∃ y ∈ T, signs p y = signs p x) :
    Covered m r ↔ ∀ y ∈ T, regular p (signs p y) → g (signs p y) := by
  classical
  constructor
  · intro h y _ hy
    have hd := ((covered_iff_dense m r).mp h).inter_of_isOpen_right
      (q.dense_setOf_eval_ne_zero hq) (isOpen_ne_fun q.continuous_eval continuous_const)
    have locally (i : Fin n) : ∀ᶠ x in 𝓝 y, signs p x i = signs p y i := by
      by_cases hi : p i = 0
      · simp [signs,hi]
      have hn : MvPolynomial.eval y (p i) ≠ 0 := sign_ne_zero.mp (hy i hi)
      exact ((continuousAt_sign_of_ne_zero hn).comp
        (f := fun x : Vec r => MvPolynomial.eval x (p i))
        (p i).continuous_eval.continuousAt).preimage_mem_nhds
          ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
    have nb : {x | signs p x = signs p y} ∈ 𝓝 y := by
      filter_upwards [eventually_all.mpr locally] with x hx using funext hx
    obtain ⟨x,⟨hx,hqx⟩,he⟩ := hd.inter_nhds_nonempty nb
    change signs p x = signs p y at he
    rw [← he] at hy ⊢
    exact (desc x hqx hy).mp hx
  · intro all
    let I := Finset.univ.filter fun i => p i ≠ 0
    have hn : (∏ i ∈ I, p i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ hi => (Finset.mem_filter.mp hi).2
    apply (covered_iff_genericExact m r).mpr
    refine ⟨_,mul_ne_zero hq hn,?_⟩
    intro x hx
    rw [map_mul,map_prod] at hx
    have reg : regular p (signs p x) := by
      intro i hi
      exact sign_ne_zero.mpr (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    obtain ⟨y,hy,he⟩ := samples x reg
    apply (desc x (left_ne_zero_of_mul hx) reg).mpr
    rw [← he] at reg ⊢
    exact all y hy reg

/-- An unconditional finite-sign characterization. This existence theorem
does not extract an algorithm for constructing the sign description. -/
theorem finite_sign_test (m r : ℕ) :
    ∃ (n : ℕ) (p : Fin n → Relation r) (g : (Fin n → SignType) → Prop) (T : Set (Vec r)),
      T.Finite ∧ signs p '' T = Set.range (signs p) ∧
      (∀ x, x ∈ outputs m r ↔ g (signs p x)) ∧
      (Covered m r ↔ ∀ y ∈ T, regular p (signs p y) → g (signs p y)) := by
  obtain ⟨n,p,g,h⟩ := (outputs_semialgebraic m r).exists_eq_setOf_sign_eval
  obtain ⟨T,ft,hit⟩ := exists_finite_image_sign_eval_eq p
  change signs p '' T = Set.range (signs p) at hit
  have he : ∀ x, x ∈ outputs m r ↔ g (signs p x) := fun x => Set.ext_iff.mp h x
  refine ⟨n,p,g,T,ft,hit,he,sign_test (q:=1) one_ne_zero (fun x _ _ => he x) ?_⟩
  intro x _
  exact (show signs p x ∈ signs p '' T by rw [hit]; exact ⟨x,rfl⟩)

#print axioms MF25.sign_test
#print axioms MF25.finite_sign_test
#print axioms MF25.Universal.all_outputs
#print axioms MF25.outputs_semialgebraic
#print axioms MF25.covered_iff_genericExact
#print axioms MF25.greatest_genericExact
end MF25
