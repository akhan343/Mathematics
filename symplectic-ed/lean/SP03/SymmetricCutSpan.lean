module
public import SP03.SymmetricCutDegree

/-! Every finite complex quotient by quadratics is spanned through the number of variables. -/
@[expose] public section
noncomputable section
namespace SP03.QuadSpan
open Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {ι R : Type} [CommRing R]
open Window
variable [Algebra ℂ R] (q : S ι ℂ →ₐ[ℂ] R)
theorem q_along (i : ι) (p : Polynomial ℂ) :
    q (along i p) = (p.map (algebraMap ℂ R)).eval (coord q i) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => rw [map_add,map_add,h,k,Polynomial.map_add,Polynomial.eval_add]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,along,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,map_mul,map_pow,
      show q (C z)=algebraMap ℂ R z from q.commutes _]
    simp [coord]

variable [Fintype ι] {ρ : Type} [Fintype ρ]
theorem row {p : ρ → S ι ℂ} (k : ∀ i, p i ∈ words ι ℂ 2)
    (b : ∀ i, q (p i)=0) {u : S ι ℂ} (h : u ∈ Ideal.span (Set.range p)) :
    ∃ w : ι → S ι R, (∀ i, Small (V q 1) (w i)) ∧ w ⬝ᵥ delta (coord q) = push ι R u := by
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have t (i) : ∃ w : ι → S ι R, (∀ j, Small (V q 1) (w j)) ∧
      w ⬝ᵥ delta (coord q) = push ι R (p i) := by
    obtain ⟨r,l,e⟩ := diffs_two q (k i)
    rw [b,map_zero,sub_zero] at e
    exact ⟨r,l,e⟩
  choose r l e using t
  refine ⟨∑ i, push ι R (a i) • r i,?_,?_⟩
  · intro j
    rw [Finset.sum_apply]
    exact Small.sum _ _ (fun i _ => (l i j).factor _)
  rw [sum_dotProduct,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [smul_dotProduct,smul_eq_mul,e,map_mul])

theorem span [Module.Finite ℂ R] (sur : Function.Surjective q) {p : ρ → S ι ℂ}
    (k : ∀ i, p i ∈ words ι ℂ 2)
    (ker : ∀ f, q f = 0 ↔ f ∈ Ideal.span (Set.range p)) :
    V q (Fintype.card ι) = ⊤ := by
  classical
  nontriviality R
  let a := algebraMap ℂ R
  let f (i) := minpoly ℂ (coord q i)
  have g (i) : IsIntegral ℂ (coord q i) := Algebra.IsIntegral.isIntegral _
  have b (i) : (f i).Monic := minpoly.monic (g i)
  have m (i) : 0 < (f i).natDegree := minpoly.natDegree_pos (g i)
  have z (i) : ((f i).map a).eval (coord q i) = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  have t (i) : along i (f i) ∈ Ideal.span (Set.range p) := by
    rw [← ker,q_along]; exact z i
  have l (i) : q (p i)=0 := (ker _).mpr (Ideal.subset_span ⟨i,rfl⟩)
  choose r u e using fun i => row q k l (t i)
  let M : Matrix ι ι (S ι R) := Matrix.of r
  have d : M *ᵥ delta (coord q) = separated (fun i => (f i).map a) :=
    funext fun i => (e i).trans (along_map i (f i)).symm
  exact interpolate q sur (fun _ => rfl) f b m z d _ (bounded q M u)

#print axioms span

end SP03.QuadSpan
end
