module
public import SP03.FunctionField

/-! Two-sided quotient certificates. Polynomial identities give an upper
bound. Commuting multiplication operators and a cyclic vector give the
matching lower bound. -/
@[expose] public section
noncomputable section
namespace SP03.Certificate
open Module MvPolynomial
variable {ι ρ K : Type} [Field K] {d : ℕ}

abbrev Polys (ι K : Type) [Field K] := MvPolynomial ι K
abbrev Alg (p : ρ → Polys ι K) := Polys ι K ⧸ Ideal.span (Set.range p)
def proj (p : ρ → Polys ι K) : Polys ι K →ₐ[K] Alg p :=
  Ideal.Quotient.mkₐ K (Ideal.span (Set.range p))
abbrev Op (K : Type) [Field K] (d : ℕ) := End K (Fin d → K)

open scoped IsMulCommutative in
def interpret (M : ι → Op K d) (h : ∀ i j, Commute (M i) (M j)) :
    Polys ι K →ₐ[K] Op K d := by
  let S := Algebra.adjoin K (Set.range M)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact h i j)
  let v (i : ι) : S := ⟨M i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  exact S.val.comp (aeval v)

open scoped IsMulCommutative in
theorem interpret_X (M : ι → Op K d) (h : ∀ i j, Commute (M i) (M j)) (i : ι) :
    interpret M h (X i) = M i := by
  have : IsMulCommutative (Algebra.adjoin K (Set.range M)) := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact h i j)
  unfold interpret
  rw [AlgHom.comp_apply,aeval_X]
  rfl

variable [Fintype ρ] {p : ρ → Polys ι K} {b : Fin d → Polys ι K}

def Reduction (p : ρ → Polys ι K) (b : Fin d → Polys ι K) (q : Polys ι K) :=
  ∃ (c : Fin d → K) (a : ρ → Polys ι K),
    (∑ j, c j • b j) - q = ∑ i, a i * p i

def Upper (p : ρ → Polys ι K) (b : Fin d → Polys ι K) :=
  Reduction p b 1 ∧ ∀ i j, Reduction p b (b j * X i)

def Lower (p : ρ → Polys ι K) (b : Fin d → Polys ι K) :=
  ∃ (M : ι → Op K d) (h : ∀ i j, Commute (M i) (M j)) (v : Fin d → K),
    (∀ i, interpret M h (p i) = 0) ∧
    ∀ j k, interpret M h (b j) v k = if j=k then 1 else 0

def Complete (p : ρ → Polys ι K) (d : ℕ) :=
  ∃ b : Fin d → Polys ι K, Upper p b ∧ Lower p b

theorem reduction_iff (q : Polys ι K) :
    Reduction p b q ↔ proj p q ∈ Submodule.span K (Set.range (proj p ∘ b)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  have eq : (∑ j, c j • (proj p ∘ b) j) = proj p (∑ j, c j • b j) := by
    simp [map_sum]
  rw [eq,proj,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq,Ideal.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ => eq_comm

theorem upper_iff :
    Upper p b ↔ Submodule.span K (Set.range (proj p ∘ b)) = ⊤ := by
  let S := Submodule.span K (Set.range (proj p ∘ b))
  simp only [Upper,reduction_iff]
  constructor
  · rintro ⟨one,step⟩
    have stable (i : ι) {x : Alg p} (hx : x ∈ S) : x * proj p (X i) ∈ S := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        simpa only [map_mul,Function.comp_apply] using step i j
      | zero => rw [zero_mul]; exact S.zero_mem
      | add x y _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
      | smul c x _ hx => rw [smul_mul_assoc]; exact S.smul_mem c hx
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span (Set.range p)) x
    change proj p q ∈ S
    induction q using MvPolynomial.induction_on with
    | C c =>
      have e : C c = c • (1 : Polys ι K) := by rw [MvPolynomial.smul_eq_C_mul,mul_one]
      rw [e,map_smul]
      exact S.smul_mem c one
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | mul_X f i hf => rw [map_mul]; exact stable i hf
  · intro h
    rw [h]
    exact ⟨Submodule.mem_top,fun _ _ => Submodule.mem_top⟩

theorem upper_bound (h : Upper p b) : finrank K (Alg p) ≤ d := by
  have z := finrank_range_le_card (R:=K) (proj p ∘ b)
  unfold Set.finrank at z
  rwa [upper_iff.mp h,finrank_top,Fintype.card_fin] at z

omit [Fintype ρ] in
theorem lower_independent (h : Lower p b) : LinearIndependent K (proj p ∘ b) := by
  obtain ⟨M,r,v,zero,act⟩ := h
  let f := interpret M r
  have le : Ideal.span (Set.range p) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact zero i
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e : proj p (∑ j, c j • b j) = 0 := by simpa [map_sum] using hc
  have z : f (∑ j, c j • b j) = 0 := le (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have zi := congrFun (LinearMap.congr_fun z v) i
  simpa [f,map_sum,LinearMap.sum_apply,Finset.sum_apply,act] using zi

omit [Fintype ρ] in
theorem lower_bound [Module.Finite K (Alg p)] (h : Lower p b) : d ≤ finrank K (Alg p) := by
  simpa using (lower_independent h).fintype_card_le_finrank

theorem complete_iff [Module.Finite K (Alg p)] :
    Complete p d ↔ finrank K (Alg p) = d := by
  constructor
  · rintro ⟨b,u,l⟩
    exact le_antisymm (upper_bound u) (lower_bound l)
  intro eq
  let B := Module.finBasisOfFinrankEq K (Alg p) eq
  have sur : Function.Surjective (proj p) := Ideal.Quotient.mkₐ_surjective _ _
  choose b hb using fun i => sur (B i)
  refine ⟨b,upper_iff.mpr ?_,?_⟩
  · rw [show proj p ∘ b = B from funext hb,B.span_eq]
  let e := B.equivFun
  let φ := ((e.conjAlgEquiv K).toAlgHom.comp (Algebra.lmul K (Alg p))).comp (proj p)
  let M := fun i => φ (X i)
  have h : ∀ i j, Commute (M i) (M j) := fun i j =>
    (Commute.all (X i : Polys ι K) (X j)).map φ
  have a : interpret M h = φ := MvPolynomial.algHom_ext (interpret_X M h)
  refine ⟨M,h,e 1,?_,?_⟩
  · intro i
    have z : proj p (p i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    rw [a]
    simp only [φ,AlgHom.comp_apply,z,map_zero]
  · intro j k
    rw [a]
    change (e.conjAlgEquiv K (Algebra.lmul K (Alg p) (proj p (b j)))) (e 1) k = _
    rw [LinearEquiv.conjAlgEquiv_apply_apply,e.symm_apply_apply,hb]
    change e (B j * 1) k = _
    rw [mul_one]
    exact B.equivFun_self j k

end SP03.Certificate

namespace SP03
open Certificate

theorem generic_certificate (m d : ℕ) :
    GenericCount m d ↔ Complete (symbolicEquations m) d := by
  have : Module.Finite (DataField m) (Alg (symbolicEquations m)) := function_field_finite m
  rw [complete_iff,symbolic_count]

theorem rank_four_certificate :
    GenericCount 4 31392 ↔ Complete (symbolicEquations 4) 31392 :=
  generic_certificate _ _

theorem disproof_of_spanning {d : ℕ} (lt : d < 65664)
    (b : Fin d → Polys (Entry 4) (DataField 4)) (h : Upper (symbolicEquations 4) b) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro g
  have e := (symbolic_count _ _).mp (g 4 (by decide))
  have z := upper_bound h
  rw [different.1] at e
  exact lt.not_ge (e ▸ z : 65664 ≤ d)
end SP03
end
