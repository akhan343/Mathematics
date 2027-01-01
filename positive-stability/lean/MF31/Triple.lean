module

public import MF31.Median

/-!
# A coordinate permutation for the order-three action

On three copies of a real space the actions A, A² and I together have
a permutation basis. Split off the fixed vectors using I+A+A². On its
kernel use a three-term Fourier transform written entirely with real maps.
-/
@[expose] public section
namespace MF31
open Matrix Module
noncomputable section

namespace Triple
variable {n : ℕ}
local notation "V" => Fin n → ℝ

private def total (T : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  LinearMap.id + T + T.comp T

private theorem total_apply (T : V →ₗ[ℝ] V) (v : V) :
    total T v = v + T v + T (T v) := rfl

private theorem fixed (T : V →ₗ[ℝ] V) (hc : ∀ v, T (T (T v)) = v)
    (k : (total T).range) : T k = k := by
  obtain ⟨_,⟨x,rfl⟩⟩ := k
  simp only [total_apply,map_add,hc]
  abel

private theorem total_move (T : V →ₗ[ℝ] V) (hc : ∀ v, T (T (T v)) = v)
    (v : V) : total T (T v) = total T v := by
  simp only [total_apply,hc]
  abel

private theorem ker_total (T : V →ₗ[ℝ] V) (v : (total T).ker) :
    total T v = 0 := v.property

private abbrev Trip (T : V →ₗ[ℝ] V) := Fin 3 → ((total T).range × (total T).ker)

private def fourier (T : V →ₗ[ℝ] V) : Trip T →ₗ[ℝ] (Fin 3 → V) where
  toFun u := ![(u 0).1.val + (u 0).2.val + T (T (u 1).2) + T (u 2).2,
               (u 1).1.val + (u 0).2.val + T (u 1).2 + T (T (u 2).2),
               (u 2).1.val + (u 0).2.val + (u 1).2.val + (u 2).2.val]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> abel
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [smul_add]

private theorem injective (T : V →ₗ[ℝ] V) (hc : ∀ v, T (T (T v)) = v) :
    Function.Injective (fourier T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hk (j : Fin 3) : (u j).1.val = 0 := by
    have h := congrArg (total T) (congrFun hu j)
    have h' : total T (u j).1 = 0 := by
      fin_cases j <;>
        simpa [fourier,total_move T hc,ker_total] using h
    rw [total_apply,fixed T hc,fixed T hc] at h'
    funext i
    have hi := congrFun h' i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    linarith
  let x := (u 0).2.val
  let y := (u 1).2.val
  let z := (u 2).2.val
  have h0 : x + T (T y) + T z = 0 := by
    simpa [fourier,hk,x,y,z] using congrFun hu 0
  have h1 : x + T y + T (T z) = 0 := by
    simpa [fourier,hk,x,y,z] using congrFun hu 1
  have h2 : x + y + z = 0 := by
    simpa [fourier,hk,x,y,z] using congrFun hu 2
  have hy : y + T y + T (T y) = 0 := ker_total T (u 1).2
  have hz : z + T z + T (T z) = 0 := ker_total T (u 2).2
  have hx : x = 0 := by
    funext i
    have h := congrFun h0 i
    have h' := congrFun h1 i
    have h'' := congrFun h2 i
    have g := congrFun hy i
    have g' := congrFun hz i
    simp only [Pi.add_apply,Pi.zero_apply] at h h' h'' g g' ⊢
    linarith
  rw [hx,zero_add] at h0 h2
  have hE : z = -y := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  rw [hE,map_neg] at h0
  have hT := congrArg T h0
  simp only [map_add,map_neg,map_zero,hc] at hT
  have hy' : y = 0 := by
    funext i
    have h := congrFun h0 i
    have h' := congrFun hT i
    have g := congrFun hy i
    simp only [Pi.add_apply, Pi.neg_apply,Pi.zero_apply] at h h' g ⊢
    linarith
  have hz' : z = 0 := by rw [hE,hy',neg_zero]
  funext i
  apply Prod.ext
  · exact Subtype.ext (hk i)
  · apply Subtype.ext
    fin_cases i
    · exact hx
    · exact hy'
    · exact hz'


private def coordinates (T : V →ₗ[ℝ] V) (hc : ∀ v, T (T (T v)) = v) :
    Trip T ≃ₗ[ℝ] (Fin 3 → V) := by
  have hdim : finrank ℝ (Trip T) = finrank ℝ (Fin 3 → V) := by
    simp only [Trip, Module.finrank_pi_fintype, Module.finrank_prod,
      LinearMap.finrank_range_add_finrank_ker]
  exact LinearEquiv.ofBijective (fourier T) ⟨injective T hc,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (injective T hc)⟩

private def next : Equiv.Perm (Fin 3) where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by decide
  right_inv := by decide

private theorem equivariant (T : V →ₗ[ℝ] V) (hc : ∀ v, T (T (T v)) = v)
    (u : Trip T) :
    coordinates T hc (fun i => ((u i).1,(u (next i)).2)) =
      ![T (coordinates T hc u 0),T (T (coordinates T hc u 1)),coordinates T hc u 2] := by
  funext i
  fin_cases i <;> simp [coordinates,fourier,next, fixed T hc, hc] <;> abel

private def perm (α β : Type) : Equiv.Perm (Fin 3 × (α ⊕ β)) where
  toFun
    | (i,.inl k) => (i,.inl k)
    | (i,.inr h) => (next i,.inr h)
  invFun
    | (i,.inl k) => (i,.inl k)
    | (i,.inr h) => (next.symm i,.inr h)
  left_inv := by rintro ⟨i,k|h⟩ <;> simp
  right_inv := by rintro ⟨i,k|h⟩ <;> simp

private theorem perm_cube (α β : Type) : perm α β ^ 3 = 1 := by
  ext ⟨i,k|h⟩ <;> fin_cases i <;> rfl

private abbrev Ix (T : V →ₗ[ℝ] V) :=
  Fin 3 × (Fin (finrank ℝ (total T).range) ⊕ Fin (finrank ℝ (total T).ker))

private def expand (T : V →ₗ[ℝ] V) : (Ix T → ℝ) ≃ₗ[ℝ] Trip T :=
  (LinearEquiv.curry ℝ ℝ _ _).trans (LinearEquiv.piCongrRight (fun _ =>
    (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).trans
      (LinearEquiv.prodCongr (Module.finBasis ℝ (total T).range).equivFun.symm
        (Module.finBasis ℝ (total T).ker).equivFun.symm)))

private theorem expand_perm (T : V →ₗ[ℝ] V) (v : Ix T → ℝ) :
    expand T (v ∘ perm _ _) = fun i => ((expand T v i).1, (expand T v (next i)).2) := by
  rfl

private theorem relabel {α : Type} [Fintype α]
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : A ≠ 1)
    (σ : Equiv.Perm α) (L : (α → ℝ) ≃ₗ[ℝ] (Fin 3 → V)) (hs : σ^3 = 1)
    (hl : ∀ v, L (v ∘ σ) = ![A *ᵥ (L v 0), (A*A) *ᵥ (L v 1), L v 2]) :
    ∃ (m : ℕ) (τ : Equiv.Perm (Fin (m+2)))
      (F : (Fin (m+2) → ℝ) ≃ₗ[ℝ] (Fin 3 → V)),
      τ^3 = 1 ∧ τ ≠ 1 ∧ ∀ v, F (v ∘ τ) = ![A *ᵥ (F v 0), (A*A) *ᵥ (F v 1), F v 2] := by
  have hs' : σ ≠ 1 := by
    intro e
    apply hn
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨v,hv⟩ := L.surjective ![x,0,0]
    have h := congrFun (hl v) 0
    rw [e, show v ∘ ⇑(1 : Equiv.Perm α) = v from rfl, hv] at h
    simpa using h.symm
  have hα : 1 < Fintype.card α := by
    by_contra! hc
    have := Fintype.card_le_one_iff_subsingleton.mp hc
    exact hs' (Equiv.Perm.ext (fun _ => Subsingleton.elim _ _))
  let m := Fintype.card α - 2
  let e : α ≃ Fin (m+2) := Fintype.equivFinOfCardEq (by unfold m; omega)
  let τ := e.permCongr σ
  let F := (LinearEquiv.funCongrLeft ℝ ℝ e).trans L
  refine ⟨m,τ,F,?_,?_,?_⟩
  · apply Equiv.Perm.ext
    intro i
    have h := congrArg (fun f : Equiv.Perm α => f (e.symm i)) hs
    simp only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at h
    simp [τ,pow_succ,Equiv.permCongr_apply,h]
  · intro he
    apply hs'
    apply Equiv.Perm.ext
    intro i
    have h := congrArg (fun f : Equiv.Perm _ => f (e i)) he
    simpa [τ,Equiv.permCongr_apply] using h
  · intro v
    change L ((v ∘ τ) ∘ e) = _
    have h : (v ∘ τ) ∘ e = (v ∘ e) ∘ σ := by
      funext i
      simp [τ,Equiv.permCongr_apply]
    rw [h]
    exact hl (v ∘ e)

end Triple
open Triple

/-- A real coordinate permutation model for the triple action of any
nontrivial matrix whose cube is the identity. -/
theorem cyclic_model {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hc : A^3 = 1) (hn : A ≠ 1) :
    ∃ (m : ℕ) (τ : Equiv.Perm (Fin (m+2)))
      (L : (Fin (m+2) → ℝ) ≃ₗ[ℝ] (Fin 3 → Fin n → ℝ)),
      τ^3 = 1 ∧ τ ≠ 1 ∧ ∀ v, L (v ∘ τ) = ![A *ᵥ (L v 0), (A*A) *ᵥ (L v 1), L v 2] := by
  let T := Matrix.toLin' A
  have h : ∀ v, T (T (T v)) = v := by
    intro v
    rw [pow_succ,sq] at hc
    simp only [T, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hc,
      Matrix.one_mulVec]
  refine relabel A hn (perm _ _) ((expand T).trans (coordinates T h)) (perm_cube _ _) ?_
  intro v
  rw [LinearEquiv.trans_apply, expand_perm, equivariant]
  simp only [LinearEquiv.trans_apply, T, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

end
end MF31
