module
public import SP03.GraphQuartic
public import SP03.RankOne

/-! End-to-end check of a graph equation. The univariate specialization
proves sharpness without using the previous numerical rank-one theorem. -/
@[expose] public section
noncomputable section
namespace SP03.Sample.Plane
open Matrix RankOne

def expression {R : Type} [CommRing R] (d q t : R) :=
  t^4 - 3*q*t^3 + (d^2-20*d+3*q^2-8)*t^2 +
    (-2*d^2*q+22*d*q-q^3-20*q)*t + (d-1)^2*(q^2-16*(d-1))

theorem scalar_zero (s L : ℂ) :
    expression (1+s^2-s*L) ((1+s^2)*L-4*s) (s^2*L) = 0 := by
  unfold expression
  ring

def entry (i j : Idx 1) : GraphPoly 1 := MvPolynomial.X (some (i,j))
def equation : GraphPoly 1 :=
  expression (entry l l * entry r r - entry l r * entry r l)
    (entry l l ^ 2 + entry l r ^ 2 + entry r l ^ 2 + entry r r ^ 2)
    (MvPolynomial.X none)

theorem read_eq (U A : ComplexMat 1) :
    MvPolynomial.aeval (point U A) equation = expression (delta U) (energy U) (value U A) := by
  simp [equation,expression,entry,point,flat,energy,delta]

theorem input_eq (A : ComplexMat 1) (h : Sp A) (s : ℂ) :
    let U := A + std 1 ℂ * A * (s • std 1 ℂ)
    delta U = 1+s^2-s*energy A ∧ energy U = (1+s^2)*energy A-4*s ∧
      value U A = s^2*energy A := by
  have e : delta A = 1 := by
    have t := congrArg (fun B : ComplexMat 1 => B l r)
      (show gram A=std 1 ℂ from h)
    rwa [gram_one,Matrix.smul_apply,std_lr,smul_eq_mul,mul_one] at t
  have u (B : ComplexMat 1) : value B A = energy (A-B) := by
    simp [value,pairing,trace,diag_apply,Matrix.mul_apply,energy,l,r,Fin.eq_zero]
    ring
  simp only [u]
  simp [delta,energy,l,r,Matrix.mul_apply,std_blocks,Fin.eq_zero] at e ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination (1+s^2)*e
  · linear_combination (-4*s)*e
  · ring

theorem equation_identity : pull 1 equation=0 := by
  apply (pull_zero_iff _).mpr
  intro U A c
  obtain ⟨h,K,⟨k,e⟩,_⟩ := normal_iff.mp c
  rw [skew_form k] at e
  obtain ⟨d,q,v⟩ := input_eq A h (K l r)
  rw [read_eq,e,d,q,v,scalar_zero]

def diag12 : Entry 1 → ℚ := fun i => if i.1=i.2 then (if i.1=l then 1 else 2) else 0

theorem specialize_eq : (separate 1 equation).map (MvPolynomial.eval diag12)=special ℚ := by
  simp [separate,equation,expression,entry,diag12,l,r,special,map_ofNat,Polynomial.map_ofNat]
  ring

theorem equation_degree : valueDegree equation=4 := by
  simp only [valueDegree,separate,equation,expression,entry,map_add,map_mul,map_sub,map_pow,
    map_neg,map_one,map_ofNat,MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some]
  compute_degree!

theorem exact_graph_plane : GenericCount 1 4 := by
  have i := special_irreducible
  rw [← specialize_eq] at i
  have k := specialized_exact (MvPolynomial.eval diag12) (g:=equation)
    equation_identity i (by rw [specialize_eq,equation_degree,special_degree])
  rwa [equation_degree] at k

end SP03.Sample.Plane
end
