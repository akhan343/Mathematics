module
public import SP03.Fiber
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Elementary upper bound for affine systems of bounded degree, algebraic part.
Replace a power of a variable in each monomial by the corresponding equation.
The resulting operator has finite spectrum. Away from it the evaluations
of monomials with bounded individual exponents span all functions on a finite list of distinct zeros. -/
@[expose] public section
noncomputable section
namespace SP03
open MvPolynomial Module
variable {ι : Type} {n : ℕ}

abbrev Trunc (ι : Type) (n : ℕ) := ↥(restrictTotalDegree ι ℂ n)
abbrev PowerBox (ι : Type) (d : ℕ) := ↥(restrictDegree ι ℂ d)

def powered (d : ℕ) (f : ι → MvPolynomial ι ℂ) (t : ℂ) (x : ι → ℂ) (i : ι) : ℂ :=
  eval x (f i) + t * x i ^ (d+1)

theorem box_bound [Fintype ι] (d : ℕ) : finrank ℂ (PowerBox ι d) ≤ (d+1) ^ Fintype.card ι := by
  classical
  let S : Set (ι →₀ ℕ) := {v | ∀ i, v i ≤ d}
  let u : S → ι → Fin (d+1) := fun v i => ⟨v.val i, Nat.lt_succ_of_le (v.property i)⟩
  have inj : Function.Injective u := by
    intro v w h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  let := Fintype.ofInjective u inj
  change finrank ℂ ↥(restrictSupport ℂ S) ≤ _
  rw [finrank_eq_card_basis (basisRestrictSupport ℂ S)]
  simpa using Fintype.card_le_of_injective _ inj

abbrev SqFree (ι : Type) := PowerBox ι 1

theorem squarefree_bound [Fintype ι] : finrank ℂ (SqFree ι) ≤ 2 ^ Fintype.card ι := box_bound 1

theorem interpolate (x : Fin n → ι → ℂ) (inj : Function.Injective x) (w : Fin n → ℂ) :
    ∃ p : Trunc ι n, ∀ i, eval (x i) p.val = w i := by
  classical
  have sep (i j : Fin n) : ∃ p : MvPolynomial ι ℂ,
      p.totalDegree ≤ 1 ∧ eval (x i) p = 1 ∧ (i ≠ j → eval (x j) p = 0) := by
    by_cases h : i = j
    · exact ⟨1,by simp, by simp, by simp [h]⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (inj.ne h)
    refine ⟨C (x i k - x j k)⁻¹ * (X k - C (x j k)),?_,?_,by simp⟩
    · refine (totalDegree_mul _ _).trans ?_
      simp only [totalDegree_C,zero_add]
      exact (totalDegree_sub _ _).trans (by simp)
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hk)]
  choose l hl using sep
  let p := fun i => C (w i) * ∏ j, l i j
  have deg (i : Fin n) : (p i).totalDegree ≤ n := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (Finset.sum_le_sum (s:=Finset.univ) fun j _ => (hl i j).1)
  refine ⟨⟨∑ i, p i,(mem_restrictTotalDegree _ _ _).mpr
    (totalDegree_finsetSum_le fun i _ => deg i)⟩,?_⟩
  intro i
  simp only [map_sum]
  rw [Finset.sum_eq_single i]
  · simp [p,fun j => (hl i j).2.1]
  · intro k _ h
    rw [show p k = _ from rfl,map_mul,map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ((hl k i).2.2 h),mul_zero]
  · simp

variable {d : ℕ}

theorem split_polynomial (f : ι → MvPolynomial ι ℂ) (h : ∀ i, (f i).totalDegree ≤ d+1)
    (p : MvPolynomial ι ℂ) (hp : p ∈ restrictTotalDegree ι ℂ n) :
    ∃ a : Trunc ι n, ∃ b : PowerBox ι d, ∀ (t : ℂ) (x : ι → ℂ), powered d f t x = 0 →
      eval x a.val + t * eval x p = t * eval x b.val := by
  classical
  rw [restrictTotalDegree, restrictSupport_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨v,hv,rfl⟩ := hp
    by_cases sqf : ∀ i, v i ≤ d
    · have ok : monomial v (1:ℂ) ∈ restrictDegree ι ℂ d :=
        (monomial_mem_restrictSupport _).mpr (Or.inl sqf)
      exact ⟨0,⟨_,ok⟩,fun t x _ => by simp⟩
    push Not at sqf
    obtain ⟨i,hi⟩ := sqf
    let w := v - Finsupp.single i (d+1)
    have hw : Finsupp.single i (d+1) + w = v :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    let r : MvPolynomial ι ℂ := monomial w 1
    have fact : monomial v (1:ℂ) = X i^(d+1) * r := by
      rw [X_pow_eq_monomial,show r = _ from rfl,monomial_mul_monomial,hw,one_mul]
    have deg : (monomial v (1:ℂ)).totalDegree ≤ n := by
      rw [totalDegree_monomial _ one_ne_zero]
      exact hv
    rw [fact,totalDegree_mul_of_isDomain (by simp) (by simp [r]),totalDegree_X_pow] at deg
    have ok : f i * r ∈ restrictTotalDegree ι ℂ n :=
      (mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_mul _ _).trans ((Nat.add_le_add_right (h i) _).trans deg))
    refine ⟨⟨_,ok⟩,0,fun t x hx => ?_⟩
    have z : eval x (f i) + t * x i ^ (d+1) = 0 := congrFun hx i
    simp only [fact,map_mul,map_pow,eval_X,ZeroMemClass.coe_zero,map_zero,mul_zero]
    rw [← mul_assoc,← add_mul,z,zero_mul]
  | zero => exact ⟨0,0,fun _ _ _ => by simp⟩
  | add p q _ _ ih jh =>
    obtain ⟨a,b,e⟩ := ih
    obtain ⟨c,d,g⟩ := jh
    refine ⟨a+c,b+d,fun t x hx => ?_⟩
    simp only [Submodule.coe_add,map_add]
    linear_combination e t x hx + g t x hx
  | smul c p _ ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨c • a,c • b,fun t x hx => ?_⟩
    simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,map_mul,eval_C]
    linear_combination c * e t x hx

def restrictEval (P : Submodule ℂ (MvPolynomial ι ℂ)) (x : ι → ℂ) : P →ₗ[ℂ] ℂ :=
  (aeval x).toLinearMap.comp P.subtype

theorem square_operator [Finite ι] (f : ι → MvPolynomial ι ℂ) (n : ℕ)
    (h : ∀ i, (f i).totalDegree ≤ d+1) :
    ∃ A : End ℂ (Trunc ι n), ∃ B : Trunc ι n →ₗ[ℂ] PowerBox ι d,
    ∀ t x, powered d f t x = 0 → ∀ p,
      eval x (A p + t • p).val = eval x (t • B p).val := by
  classical
  let e := Module.finBasis ℂ (Trunc ι n)
  choose a b g using fun i => split_polynomial f h (e i).val (e i).property
  let A := e.constr ℂ a
  let B := e.constr ℂ b
  refine ⟨A,B, fun t x hx p => ?_⟩
  have eq : (restrictEval (restrictTotalDegree ι ℂ n) x).comp (A + t • LinearMap.id) =
      (restrictEval (restrictDegree ι ℂ d) x).comp (t • B) := by
    apply e.ext
    intro i
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,A,B,Basis.constr_basis,map_add,map_smul]
    exact g i t x hx
  exact DFunLike.congr_fun eq p

theorem power_bound [Fintype ι] (f : ι → MvPolynomial ι ℂ)
    (h : ∀ i, (f i).totalDegree ≤ d+1) (n : ℕ) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, Many (powered d f t) n → n ≤ (d+1) ^ Fintype.card ι := by
  classical
  obtain ⟨A,B,op⟩ := square_operator f n h
  refine ⟨_,End.finite_hasEigenvalue (-A), fun t ht many => ?_⟩
  have surj : Function.Surjective (A + t • LinearMap.id : End ℂ (Trunc ι n)) := by
    apply LinearMap.surjective_of_injective
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    apply ht
    apply End.hasEigenvalue_of_hasEigenvector (x:=p)
    rw [End.hasEigenvector_iff,End.mem_eigenspace_iff]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply] at hp
    exact ⟨show -A p = _ by rw [eq_neg_of_add_eq_zero_left hp,neg_neg],hne⟩
  obtain ⟨x,inj,hx⟩ := many
  let L : PowerBox ι d →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi fun i => restrictEval (restrictDegree ι ℂ d) (x i)
  have sl : Function.Surjective L := by
    intro w
    obtain ⟨p,hp⟩ := interpolate x inj w
    obtain ⟨q,hq⟩ := surj p
    refine ⟨t • B q,?_⟩
    funext i
    change eval (x i) (t • B q).val = w i
    rw [← op t _ (hx i) q]
    change A q + t • q = p at hq
    rw [hq,hp]
  have z := (LinearMap.finrank_le_finrank_of_surjective sl).trans (box_bound d)
  simpa using z

def perturbed (f : ι → MvPolynomial ι ℂ) (t : ℂ) (x : ι → ℂ) (i : ι) : ℂ :=
  eval x (f i) + t * x i ^ 2

theorem generic_perturbation_bound [Fintype ι] (f : ι → MvPolynomial ι ℂ)
    (h : ∀ i, (f i).totalDegree ≤ 2) (n : ℕ) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, Many (perturbed f t) n → n ≤ 2 ^ Fintype.card ι :=
  power_bound (d:=1) f h n

end SP03
end
