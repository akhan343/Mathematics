module
public import SP03.MomentTransfer

/-! A finite linear test in two consecutive degrees. Ordered indices
avoid orbit representatives. Adjacent transpositions impose symmetry. -/
@[expose] public section
noncomputable section
namespace SP03.Projective
open Matrix Module
variable {R K I ρ σ τ : Type} [CommRing R] [Field K]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

def tensor (z : σ → I → ℂ) (v : τ → I → ℂ) (j : σ × τ) := z j.1 * v j.2

def Vanishes (φ : R →+* ℂ) (A : Matrix ρ τ R) (v : τ → I → ℂ) :=
  ∀ i, ∑ j, φ (A i j) • v j = 0

def times (A : Matrix ρ τ R) : Matrix (σ × ρ) (σ × τ) R :=
  Matrix.of fun i j => if i.1 = j.1 then A i.2 j.2 else 0

def exchange {κ : Type} [DecidableEq κ] (f : κ → τ) (g : κ → τ) : Matrix κ τ R :=
  selection f - selection g

def grow (A : Matrix ρ (σ × τ) R) :=
  stack (times (σ:=σ) A) (exchange id (fun j : σ × σ × τ => (j.2.1,j.1,j.2.2)))

variable {φ : R →+* ℂ}

omit [DecidableEq τ] in
theorem stack_zero {κ : Type} {A : Matrix ρ τ R} {B : Matrix κ τ R} {v : τ → I → ℂ}
    (ha : Vanishes φ A v) (hb : Vanishes φ B v) : Vanishes φ (stack A B) v := by
  rintro (i|i)
  · exact ha i
  · exact hb i

omit [DecidableEq τ] in
theorem times_zero {A : Matrix ρ τ R} {v : τ → I → ℂ} (h : Vanishes φ A v)
    (z : σ → I → ℂ) : Vanishes φ (times A) (tensor z v) := by
  rintro ⟨i,r⟩
  rw [Fintype.sum_prod_type]
  simp only [times,Matrix.of_apply,apply_ite φ,map_zero,tensor,ite_smul,zero_smul,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [← mul_smul_comm,← Finset.mul_sum,h r,mul_zero]

theorem exchange_eval {κ : Type} [DecidableEq κ] (f g : κ → τ)
    (v : τ → I → ℂ) (i : κ) :
    ∑ j, φ (exchange f g i j) • v j = v (f i) - v (g i) := by
  simp [exchange,selection,apply_ite φ,sub_smul,Finset.sum_sub_distrib]

theorem exchange_zero {κ : Type} [DecidableEq κ] (f g : κ → τ)
    (v : τ → I → ℂ) (h : ∀ i, v (f i) = v (g i)) : Vanishes φ (exchange f g) v :=
  fun i => by rw [exchange_eval,h,sub_self]

theorem grow_zero {A : Matrix ρ (σ × τ) R} {v : τ → I → ℂ} {z : σ → I → ℂ}
    (h : Vanishes φ A (tensor z v)) :
    Vanishes φ (grow A) (tensor z (tensor z v)) := by
  apply stack_zero (times_zero h z)
  apply exchange_zero
  intro i
  exact mul_left_comm _ _ _

variable [Fintype ρ]
def cut (A : Matrix ρ (σ × τ) R) (a b : σ) :=
  stack A (exchange (fun i : τ => (a,i)) (fun i => (b,i)))

theorem stable_of_cut (A : Matrix ρ (σ × τ) R) (a b : σ)
    (z : σ → I → ℂ) (v : τ → I → ℂ) (rel : Vanishes φ A (tensor z v))
    (inj : Function.Injective ((cut A a b).map φ).mulVec) :
    Stable z (z a - z b) (evaluation v).range := by
  let W := (evaluation v).range
  let V := W.map (LinearMap.mul ℂ (I → ℂ) (z a - z b))
  have all (j) : tensor z v j ∈ V := by
    apply pull_rows V _ _ inj _ j
    rintro (i|i)
    · exact (rel i).symm ▸ V.zero_mem
    · change ∑ j, φ (exchange (fun i : τ => (a,i)) (fun i => (b,i)) i j) • tensor z v j ∈ V
      rw [exchange_eval]
      exact ⟨v i,mem_evaluation _ _,sub_mul (z a) (z b) (v i)⟩
  rintro i _ ⟨c,rfl⟩
  have mem : z i * evaluation v c ∈ V := by
    change z i * ∑ j, c j • v j ∈ V
    rw [Finset.mul_sum]
    refine V.sum_mem fun j _ => ?_
    rw [mul_smul_comm]
    exact V.smul_mem _ (all (i,j))
  obtain ⟨f,hf,e⟩ := mem
  exact ⟨f,hf,e.symm⟩

abbrev Word4 (σ : Type) := σ × σ × σ × σ

/-- A finite-field condition on the linear spaces of symmetric tensors
annihilating the given quadratic rows. The extra k rows just select k
coordinates in degree four. -/
def TwoRanks (ψ : R →+* K) (A : Matrix ρ (σ × σ) R) (a b : σ) (k : ℕ) : Prop :=
  let D := grow (grow A)
  (∃ f : Fin k → Word4 σ, Function.Injective ((stack D (selection f)).map ψ).mulVec) ∧
    Function.Injective ((cut (grow D) a b).map ψ).mulVec

theorem projective_bound [Fintype I] {ψ : R →+* K} {a b : σ}
    {z : σ → I → ℂ} {A : Matrix ρ (σ × σ) R} {k : ℕ}
    (s : Separated z) (inj : Function.Injective φ) (sur : Function.Surjective ψ)
    (rel : Vanishes φ A (tensor z z)) (test : TwoRanks ψ A a b k) :
    Fintype.card I ≤ k := by
  obtain ⟨⟨f,low⟩,high⟩ := test
  let v := tensor z (tensor z (tensor z z))
  let D := grow (grow A)
  have r : Vanishes φ D v := grow_zero (grow_zero rel)
  have h := selected_bound v D φ f r (lift_injective φ inj ψ sur _ low)
  have st := stable_of_cut (grow D) a b z v (grow_zero r) (lift_injective φ inj ψ sur _ high)
  have cov (i) : ∃ u ∈ (evaluation v).range, u i ≠ 0 := by
    obtain ⟨j,hj⟩ := s.active i
    exact ⟨_,mem_evaluation v (j,j,j,j),mul_ne_zero hj (mul_ne_zero hj (mul_ne_zero hj hj))⟩
  rwa [interpolate_projective s cov st,finrank_top,finrank_fintype_fun_eq_card] at h

end SP03.Projective
end
