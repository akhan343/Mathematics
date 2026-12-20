module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic

/-! Straight-line programs, real fixed-degree density and a generic output.
The scalar field is generalized for the upper bound. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial Filter

abbrev Space (K : Type) [Field K] := Submodule K K[X]

variable {K : Type} [Field K]

def initial (K : Type) [Field K] : Space K :=
  Submodule.span K {1} ⊔ Submodule.span K {X}

def extend (V : Space K) (u : K[X]) : Space K :=
  V ⊔ Submodule.span K {u}

inductive Reach : ℕ → Space K → Prop
  | start : Reach 0 (initial K)
  | step {n V} (base : Reach n V) {f g : K[X]} (hf : f ∈ V) (hg : g ∈ V) :
      Reach (n+1) (extend V (f*g))

def Can (m : ℕ) (p : K[X]) : Prop :=
  ∃ n ≤ m, ∃ V, Reach n V ∧ p ∈ V

theorem mem_initial {p : K[X]} : p ∈ initial K ↔ ∃ a b : K, p = C a + C b * X := by
  constructor
  · intro h
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a,b,by simp [smul_eq_C_mul]⟩
  · rintro ⟨a,b,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨C a, Submodule.mem_span_singleton.mpr ⟨a, ?_⟩, C b * X,
      Submodule.mem_span_singleton.mpr ⟨b, ?_⟩, rfl⟩ <;> simp [smul_eq_C_mul]

theorem mem_extend {V : Space K} {u p : K[X]} :
    p ∈ extend V u ↔ ∃ v ∈ V, ∃ c : K, p = v + C c * u := by
  constructor
  · intro h
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨v,hv,a,by rw [smul_eq_C_mul]⟩
  · rintro ⟨v,hv,c,rfl⟩
    exact Submodule.mem_sup.mpr ⟨v,hv,_,Submodule.mem_span_singleton.mpr
      ⟨c,smul_eq_C_mul c⟩,rfl⟩

theorem old (V : Space K) (p : K[X]) : V ≤ extend V p := le_sup_left

theorem fresh (V : Space K) (p : K[X]) : p ∈ extend V p :=
  (show Submodule.span K {p} ≤ extend V p from le_sup_right)
    (Submodule.mem_span_singleton_self _)

theorem Reach.pad {n m : ℕ} {V : Space K} (h : Reach n V) (le : n ≤ m) :
    Reach m V := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    have ext : extend V (0*0) = V := by simp [extend]
    exact ext ▸ ih.step V.zero_mem V.zero_mem

theorem Can.full {m : ℕ} {p : K[X]} (h : Can m p) :
    ∃ V, Reach m V ∧ p ∈ V := by
  obtain ⟨_,le,V,prog,hp⟩ := h
  exact ⟨V,prog.pad le,hp⟩

abbrev Vec (r : ℕ) := Fin (r+1) → ℝ

def outputs (m r : ℕ) : Set (Vec r) :=
  {y | ∃ p : ℝ[X], Can m p ∧ p.degree = (r : WithBot ℕ) ∧
    ∀ i : Fin (r+1), p.coeff i = y i}

def Covered (m r : ℕ) : Prop :=
  ∀ y : Vec r, y (Fin.last r) ≠ 0 → y ∈ closure (outputs m r)

def d (m : ℕ) := sSup {r | Covered m r}

abbrev Relation (r : ℕ) := MvPolynomial (Fin (r+1)) ℝ

theorem relation_blocks {m r : ℕ} (q : Relation r) (hne : q ≠ 0)
    (van : ∀ y ∈ outputs m r, MvPolynomial.eval y q = 0) : ¬ Covered m r := by
  intro h
  have incl : closure (outputs m r) ⊆ {y | MvPolynomial.eval y q = 0} :=
    closure_minimal van (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
  apply mul_ne_zero (MvPolynomial.X_ne_zero (R := ℝ) (Fin.last r)) hne
  apply MvPolynomial.funext
  intro v
  rw [map_zero, map_mul, MvPolynomial.eval_X]
  by_cases hv : v (Fin.last r) = 0
  · exact mul_eq_zero_of_left hv _
  · exact mul_eq_zero_of_right _ (incl (h v hv))

abbrev RationalRelation (r : ℕ) := MvPolynomial (Fin (r+1)) ℚ

theorem convert_eval {r : ℕ} (x : Vec r) (q : RationalRelation r) :
    MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ) q) = MvPolynomial.aeval x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp [hp]

def Obstruction (m r : ℕ) : Prop :=
  ∃ q : RationalRelation r, q ≠ 0 ∧ ∀ y ∈ outputs m r, MvPolynomial.aeval y q = 0

theorem Obstruction.blocks (h : Obstruction m r) : ¬ Covered m r := by
  obtain ⟨q,qn,hq⟩ := h
  apply relation_blocks (MvPolynomial.map (algebraMap ℚ ℝ) q)
  · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective)).mpr qn
  · intro y hy; rw [convert_eval]; exact hq y hy

/-- A real output avoiding any finite collection of nonzero equations. -/
theorem avoid {m r : ℕ} (h : ¬ Obstruction m r) (s : Finset (RationalRelation r)) :
    ∃ p : ℝ[X], Can m p ∧ p.degree = (r : WithBot ℕ) ∧
      ∀ q ∈ s, q ≠ 0 → MvPolynomial.aeval (fun i : Fin (r+1) => p.coeff i) q ≠ 0 := by
  classical
  let t := s.filter (· ≠ 0)
  have hn : (∏ q ∈ t, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ hq => (Finset.mem_filter.mp hq).2)
  have aux : ¬ ∀ y ∈ outputs m r, MvPolynomial.aeval y (∏ q ∈ t, q) = 0 := fun v => h ⟨_,hn,v⟩
  push Not at aux
  obtain ⟨y,⟨p,can,deg,he⟩,hy⟩ := aux
  refine ⟨p,can,deg,fun q hq nq => ?_⟩
  rw [map_prod] at hy
  rw [show (fun i : Fin (r+1) => p.coeff i) = y from funext he]
  exact Finset.prod_ne_zero_iff.mp hy _ (Finset.mem_filter.mpr ⟨hq,nq⟩)

section Lift
variable {I : Type} (u : Ultrafilter I)
abbrev Ultra (u : Ultrafilter I) := Germ (u : Filter I) ℝ

def project : (I → ℝ) →+* Ultra u where
  toFun f := (f : Ultra u)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def diagonal : ℝ →+* Ultra u := (project u).comp (Pi.constRingHom I ℝ)

def Lifts (f : I → ℝ[X]) (p : (Ultra u)[X]) : Prop :=
  ∀ n, p.coeff n = project u (fun i => (f i).coeff n)

theorem lift_C (a : I → ℝ) : Lifts u (fun i => C (a i)) (C (project u a)) := by
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · simp [coeff_C,hn]; rfl

theorem lift_X : Lifts u (fun _ => X) X := by
  intro n
  by_cases hn : n = 1
  · subst n; simp; rfl
  · simp [coeff_X,Ne.symm hn]; rfl

variable {u} {f g : I → ℝ[X]} {p q : (Ultra u)[X]}

theorem Lifts.add (h : Lifts u f p) (k : Lifts u g q) :
    Lifts u (fun i => f i + g i) (p+q) := by
  intro n
  simp only [coeff_add, h n, k n]
  rfl

theorem Lifts.mul (h : Lifts u f p) (k : Lifts u g q) :
    Lifts u (fun i => f i * g i) (p*q) := by
  intro n
  simp only [coeff_mul, h _, k _]
  rw [show (fun i => ∑ z ∈ Finset.antidiagonal n, (f i).coeff z.1 * (g i).coeff z.2) =
      ∑ z ∈ Finset.antidiagonal n, ((fun i => (f i).coeff z.1) * (fun i => (g i).coeff z.2)) from
        by ext; simp, map_sum]
  rfl

theorem lift_space (u : Ultrafilter I) (m : ℕ) (V : I → Space ℝ)
    (h : ∀ i, Reach m (V i)) :
    ∃ W : Space (Ultra u), Reach m W ∧
      ∀ f : I → ℝ[X], (∀ i, f i ∈ V i) → ∃ p ∈ W, Lifts u f p := by
  induction m generalizing V with
  | zero =>
    refine ⟨_,Reach.start,fun f hf => ?_⟩
    have eq (i) : V i = initial ℝ := by have hi := h i; generalize V i = W at *; cases hi; rfl
    choose a b hab using fun i => mem_initial.mp (eq i ▸ hf i)
    refine ⟨_,mem_initial.mpr ⟨project u a,project u b,rfl⟩,?_⟩
    rw [funext hab]
    exact (lift_C u a).add ((lift_C u b).mul (lift_X u))
  | succ n ih =>
    have split (i) : ∃ U, Reach n U ∧ ∃ f ∈ U, ∃ g ∈ U, V i = extend U (f*g) := by
      have hi := h i
      generalize V i = W at *
      cases hi with
      | step base hf hg => exact ⟨_,base,_,hf,_,hg,rfl⟩
    choose U hu a ha b hb eq using split
    obtain ⟨W,hw,H⟩ := ih U hu
    obtain ⟨A,hA,ea⟩ := H a ha
    obtain ⟨B,hB,eb⟩ := H b hb
    refine ⟨_,hw.step hA hB,fun f hf => ?_⟩
    choose v hv c e using fun i => mem_extend.mp (show f i ∈ extend (U i) (a i*b i) by
      rw [← eq]; exact hf i)
    obtain ⟨w,hW,ew⟩ := H v hv
    refine ⟨_,mem_extend.mpr ⟨w,hW,project u c,rfl⟩,?_⟩
    rw [funext e]
    exact ew.add ((lift_C u c).mul (ea.mul eb))

theorem lift_eval (u : Ultrafilter I) {r : ℕ} (x : I → Vec r) (q : RationalRelation r) :
    letI := ((diagonal u).comp (algebraMap ℚ ℝ)).toAlgebra
    MvPolynomial.aeval (fun j => project u (fun i => x i j)) q =
      project u (fun i => MvPolynomial.aeval (x i) q) := by
  let _ := ((diagonal u).comp (algebraMap ℚ ℝ)).toAlgebra
  induction q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add]; rw [hp,hq]; rfl
  | mul_X p n hp => simp only [map_mul,MvPolynomial.aeval_X]; rw [hp]; rfl

end Lift

/-- Every Zariski-dense fixed-degree family has a generic circuit over a field extension. -/
theorem generic_output {m r : ℕ} (h : ¬ Obstruction m r) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (p : K[X]),
      Can m p ∧ p.natDegree = r ∧
      AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i) := by
  classical
  let I := Finset (RationalRelation r)
  let u := Ultrafilter.of (atTop : Filter I)
  let _ := ((diagonal u).comp (algebraMap ℚ ℝ)).toAlgebra
  choose f hf hd ha using avoid h
  choose V hV hv using fun i => (hf i).full
  obtain ⟨W,hW,H⟩ := lift_space u m V hV
  obtain ⟨p,hp,ep⟩ := H f hv
  have ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i) := by
    rw [algebraicIndependent_iff]
    intro q hq
    by_contra nq
    simp only [ep _] at hq
    rw [lift_eval u (fun i j => (f i).coeff j) q] at hq
    have ev := (Germ.coe_eq (l := (u : Filter I))
      (f := fun i => MvPolynomial.aeval (fun j : Fin (r+1) => (f i).coeff j) q)
      (g := fun _ => (0:ℝ))).mp hq
    have inc : ∀ᶠ i in (u : Filter I), ({q} : I) ≤ i :=
      (Ultrafilter.of_le _) (eventually_ge_atTop ({q} : I))
    obtain ⟨i,hi,ei⟩ := (inc.and ev).exists
    exact ha i q (hi (Finset.mem_singleton_self q)) nq ei
  refine ⟨Ultra u,inferInstance,inferInstance,p,⟨m,le_rfl,W,hW,hp⟩,
    natDegree_eq_of_le_of_coeff_ne_zero ?_ (ai.ne_zero (Fin.last r)),ai⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [ep,show (fun i => (f i).coeff n) = 0 from funext fun i =>
    coeff_eq_zero_of_degree_lt (by rw [hd i];exact_mod_cast hn),map_zero]
end MF25
