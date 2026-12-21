module
public import SP03.MomentSystem

/-! Iterating a hyperplane section bound. Only injectivity of matrices
with polynomial entries is carried from a finite field to the complex numbers. -/
@[expose] public section
noncomputable section
namespace SP03.Projective
open Matrix Module
variable {R K I ρ σ τ : Type} [CommRing R] [Field K]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

def Null (ψ : R →+* K) (A : Matrix ρ τ R) (v : τ → K) : Prop :=
  ∀ i, ∑ j, ψ (A i j) * v j = 0

variable {ψ : R →+* K}

omit [DecidableEq τ] in
theorem null_stack {κ : Type} {A : Matrix ρ τ R} {B : Matrix κ τ R} {v : τ → K} :
    Null ψ (stack A B) v ↔ Null ψ A v ∧ Null ψ B v :=
  ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,by
    rintro ⟨h,g⟩ (i|i)
    · exact h i
    · exact g i⟩

omit [DecidableEq τ] in
theorem null_injective {A : Matrix ρ τ R} (test : ∀ v, Null ψ A v → v = 0) :
    Function.Injective (A.map ψ).mulVec := by
  change Function.Injective (A.map ψ).mulVecLin
  rw [injective_iff_map_eq_zero]
  exact fun v h => test v fun i => congrFun h i

theorem null_exchange {κ : Type} [DecidableEq κ] {f g : κ → τ} {v : τ → K}
    (h : Null ψ (exchange f g) v) (i : κ) : v (f i) = v (g i) := by
  simpa [exchange,selection,apply_ite ψ,sub_mul,Finset.sum_sub_distrib,
    sub_eq_zero] using h i

omit [DecidableEq τ] in
theorem null_times {A : Matrix ρ τ R} {v : σ × τ → K} (h : Null ψ (times A) v)
    (i : σ) : Null ψ A (fun j => v (i,j)) := by
  intro r
  have t := h (i,r)
  rw [Fintype.sum_prod_type] at t
  simpa only [times,of_apply,apply_ite ψ,map_zero,ite_mul,zero_mul,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] using t

theorem null_grow {A : Matrix ρ (σ × τ) R} {v : σ × σ × τ → K}
    (h : Null ψ (grow A) v) :
    (∀ i, Null ψ A (fun j => v (i,j))) ∧
      ∀ i j k, v (i,j,k) = v (j,i,k) :=
  ⟨null_times (null_stack.mp h).1,fun i j k => null_exchange (null_stack.mp h).2 (i,j,k)⟩

theorem null_cut {A : Matrix ρ (σ × τ) R} {v : σ × τ → K} {a b : σ}
    (h : Null ψ (cut A a b) v) :
    Null ψ A v ∧ ∀ k, v (a,k) = v (b,k) :=
  ⟨(null_stack.mp h).1, null_exchange (null_stack.mp h).2⟩

theorem null_child {A : Matrix ρ (σ × τ) R} {v : σ × σ × τ → K} {a b : σ}
    (h : Null ψ (cut (grow A) a b) v) (i : σ) :
    Null ψ (cut A a b) (fun j => v (i,j)) := by
  obtain ⟨g,z⟩ := null_cut h
  obtain ⟨c,s⟩ := null_grow g
  apply null_stack.mpr
  refine ⟨c i,?_⟩
  intro k
  have e : v (i,a,k) = v (i,b,k) := (s i a k).trans ((z (i,k)).trans (s b i k))
  simp [exchange,selection,apply_ite ψ,sub_mul,Finset.sum_sub_distrib,e]

def Detected (ψ : R →+* K) (A : Matrix ρ τ R) (l : List τ) : Prop :=
  ∀ v, Null ψ A v → (∀ j ∈ l, v j = 0) → v = 0

theorem detected_inj {A : Matrix ρ τ R} {l : List τ} (d : Detected ψ A l) :
    Function.Injective ((stack A (selection l.get)).map ψ).mulVec := by
  apply null_injective
  intro v h
  obtain ⟨ha,hs⟩ := null_stack.mp h
  apply d _ ha
  intro j hj
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hj
  simpa [selection,apply_ite ψ] using hs i

variable [Fintype ρ] {φ : R →+* ℂ}

theorem section_rank (inj : Function.Injective φ) (sur : Function.Surjective ψ)
    {A : Matrix ρ (σ × τ) R} {a b : σ} {z : σ → I → ℂ} {v : τ → I → ℂ}
    (rel : Vanishes φ A (tensor z v)) {l : List (σ × τ)}
    (test : Detected ψ (cut A a b) l) :
    finrank ℂ (evaluation (tensor z v)).range ≤ finrank ℂ (evaluation v).range + l.length := by
  let W := (evaluation v).range
  let V := W.map (LinearMap.mul ℂ (I → ℂ) (z a - z b))
  let E := evaluation (tensor z v ∘ l.get)
  have h := lift_injective φ inj ψ sur _ (detected_inj test)
  have mem (j) : tensor z v j ∈ V ⊔ E.range := by
    apply pull_rows _ _ _ h
    rintro ((i|i)|i)
    · exact (rel i).symm ▸ Submodule.zero_mem _
    · apply Submodule.mem_sup_left
      change ∑ j, φ (exchange (fun i : τ => (a,i)) (fun i => (b,i)) i j) • tensor z v j ∈ V
      rw [exchange_eval]
      exact ⟨_,mem_evaluation v i,sub_mul (z a) (z b) (v i)⟩
    · apply Submodule.mem_sup_right
      simpa [E,stack,selection,apply_ite φ] using mem_evaluation (tensor z v ∘ l.get) i
  have sub : (evaluation (tensor z v)).range ≤ V ⊔ E.range := by
    rintro _ ⟨c,rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem j)
  refine (Submodule.finrank_mono sub).trans ?_
  have f := Submodule.finrank_sup_add_finrank_inf_eq V E.range
  have u : finrank ℂ V ≤ finrank ℂ W := Submodule.finrank_map_le _ _
  have w := LinearMap.finrank_range_le E
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at w
  change _ ≤ finrank ℂ W + l.length
  omega

end SP03.Projective
end
