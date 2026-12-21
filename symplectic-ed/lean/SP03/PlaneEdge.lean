module
public import SP03.PlaneNull
public import SP03.ConstantField

/-! A varying scalar cannot be an eigenvalue of a constant matrix. This excludes a doubly null endpoint. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


theorem constant_eigen {n : ℕ} (δ : Derivation ℚ ℂ ℂ) {a : ℂ} (n₀ : δ a≠0)
    {M : Sq n ℂ} (h : ∀ i j, δ (M i j)=0) {x : Fin n → ℂ}
    (v : M *ᵥ x=a • x) : x=0 := by
  let R : Subalgebra ℚ ℂ := Algebra.adjoin ℚ (Set.range (fun p : Fin n × Fin n => M p.1 p.2))
  have z : Transcendental R a := by
    apply diff_transcendental δ n₀
    intro y e
    induction e using Algebra.adjoin_induction with
    | mem w t => obtain ⟨p,rfl⟩ := t; exact h _ _
    | algebraMap r => exact δ.map_algebraMap r
    | add _ _ _ _ e f => rw [map_add,e,f,add_zero]
    | mul _ _ _ _ e f => rw [Derivation.leibniz,e,f,smul_zero,smul_zero,add_zero]
  let N : Sq n R := of fun i j => ⟨M i j, Algebra.subset_adjoin ⟨(i,j),rfl⟩⟩
  by_contra b
  let T : Module.End ℂ (Fin n → ℂ) := M.mulVecLin
  have k : T.HasEigenvalue a :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr v,b⟩
  apply z
  refine ⟨N.charpoly,N.charpoly_monic.ne_zero,?_⟩
  rw [Polynomial.aeval_def,← Polynomial.eval_map, ← Matrix.charpoly_map]
  have t := (T.hasEigenvalue_iff_isRoot_charpoly a).mp k
  rw [show T=M.mulVecLin from rfl,charpoly_mulVecLin] at t
  exact t

theorem root_fixed {x : ℂ} (e : x*x= -1) (δ : Derivation ℚ ℂ ℂ) : δ x=0 := by
  have k := congrArg δ e
  rw [Derivation.leibniz,smul_eq_mul,map_neg,δ.map_one_eq_zero,neg_zero] at k
  exact (mul_eq_zero.mp (add_self_eq_zero.mp k)).resolve_left fun n => by simp [n] at e

theorem impossible_edge {a b c d α β x y p q : ℂ} (δ : Derivation ℚ ℂ ℂ)
    (u : δ a ≠ 0) (v : δ b=0) (w : δ c=0) (t : δ d=0)
    (A : α*α= -1) (B : β*β= -1)
    (h₁ : a*x - c*p = d*(β*q)-b*(α*y))
    (h₂ : -(a*y - d*q) = c*(β*p)-b*(α*x))
    (g₁ : a*p - c*x = d*(α*y)-b*(β*q))
    (g₂ : -(a*q - d*y) = c*(α*x)-b*(β*p)) :
    x=0 ∧ y=0 ∧ p=0 ∧ q=0 := by
  let M : Sq 4 ℂ := !![0,-b*α,c,d*β; b*α,0,-c*β,d; c,d*α,0,-b*β; -c*α,d,b*β,0]
  have h (i j) : δ (M i j)=0 := by
    fin_cases i <;> fin_cases j <;>
      simp [M,Derivation.leibniz,root_fixed A δ,root_fixed B δ,v,w,t]
  have e : M *ᵥ ![x,y,p,q]=a • ![x,y,p,q] := by
    funext i
    fin_cases i <;> simp [M,mulVec,dotProduct,Fin.sum_univ_succ]
    · linear_combination -h₁
    · linear_combination h₂
    · linear_combination -g₁
    · linear_combination g₂
  have f := constant_eigen δ u h e
  exact ⟨congrFun f 0,congrFun f 1,congrFun f 2,congrFun f 3⟩

end Pole

end SP03.Series.Gauge.Plane
end

