module
public import SP03.GaugeSize

/-! Polynomial growth in the ambient rank for every fixed limiting rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

open MvPolynomial
variable {U : ComplexMat m} {E : Thin m r}

theorem delete (w : Slot r → ℂ) (i : Letter r) :
    polys (plain E U) (w ∘ some) i = polys (rows E U) w (some i) := by
  have e : input (arg w)=w ∘ some := by
    funext j
    rcases j with ⟨_|_,j,k⟩ <;> rfl
  have t : transport (eval (w ∘ some)) (polynomials E U) =
      transport (eval w) (assemble E U C X) := by
    have g {ι κ : Type} (A : Matrix ι κ ℂ) : (A.map C).map (eval w)=A := by
      ext
      simp
    have x (b) : (read X b).map (eval w)=read w b := by
      ext
      simp [read]
    rw [← e,evaluate,assemble,map_program,g,g,g,x,x,eval_C]
    rfl
  rcases i with ⟨_|_,i,j⟩
  · exact congrArg (fun out => out.2.2 i j) t
  · exact congrArg (fun out => out.2.1 i j) t

theorem plain_reg (a : AlgebraicIndependent ℚ (flat U))
    (w : Zeros E U) : RegularAt (polys (plain E U)) (w.val ∘ some) := by
  intro y
  obtain ⟨z,k⟩ := simple a E w.val w.property (fun i => Option.elim i 0 y)
  refine ⟨z ∘ some,hasDerivAt_pi.mpr fun i => ?_⟩
  have e (t : ℂ) : polys (plain E U) (w.val ∘ some+t • z ∘ some) i =
      polys (rows E U) (w.val+t • z) (some i) := delete (w.val+t • z) i
  simp_rw [e]
  exact hasDerivAt_pi.mp k (some i)

theorem smooth {ι : Type} [Fintype ι] (p : ι → MvPolynomial ι ℂ) :
    ContDiff ℂ 1 (polys p) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℂ 1 (fun x => eval x (p i))
  induction p i using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; fun_prop
  | add f g u v => simp only [map_add]; exact u.add v
  | mul_X f j u => simp only [map_mul,eval_X]; exact u.mul (by fun_prop)

theorem growth (h : r ≤ m) : centreCount m r ≤ (8*m*r+1)^(2*r^2) := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨e⟩ := exact_count h a
  let u := ((rootEquiv h U).trans e).symm
  let x := fun i => (u i).val ∘ some
  have inj : Function.Injective x := by
    intro i j b
    apply u.injective
    apply (rootEquiv h U).injective
    apply Subtype.ext
    exact Prod.ext (Matrix.ext fun k l => congrFun b (true,k,l))
      (Matrix.ext fun k l => congrFun b (false,k,l))
  have z (i) : polys (plain (incl h ℂ) U) (x i) = 0 := by
    funext j
    exact (delete (u i).val j).trans (congrFun (u i).property _)
  rw [← size]
  exact simple_polynomial_bound (8*m*r) (smooth _) (plain (incl h ℂ) U)
    (fun _ _ => rfl) (plain_degree _ _) x inj z (fun i => plain_reg a (u i))

end SP03.Series.Gauge
end
