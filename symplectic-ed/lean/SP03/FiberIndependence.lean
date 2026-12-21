module
public import SP03.FiberSaturation

/-! Lifts of independent residue classes stay independent on the generic point of any polynomial arc. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}


open scoped nonZeroDivisors
variable {D : ComplexMat m} {U : Mat m ArcRing}
def cl {L : Type} [Field L] (A : Mat m L) := Ideal.Quotient.mkₐ L (ideal A)

theorem linear_membership {L : Type} [Field L] {A : Mat m L}
    {p : Fin k → PrimeFiber.Pol m L} {c : Fin k → L} :
    (∑ i, C (c i)*p i) ∈ ideal A ↔ ∑ i,c i • cl A (p i)=0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change cl A (∑ i, C (c i)*p i)=0 ↔ _
  simp only [← MvPolynomial.smul_eq_C_mul,map_sum,map_smul]

variable {p : Fin k → PrimeFiber.Pol m ArcRing}

theorem independent_lifts (a : Polynomial.constantCoeff.mapMatrix U=D)
    (f : Finite {Y // critical D Y})
    (b : LinearIndependent ℂ (fun i => cl D (MvPolynomial.map Polynomial.constantCoeff (p i))))
    (x : Fin k → ArcRing) (h : (∑ i,C (x i)*p i)∈ideal U) (j : Fin k) : x j=0 := by
  by_contra t
  suffices ∀ n, ∀ y : Fin k → ArcRing, (∑ i,C (y i)*p i)∈ideal U →
      y j≠0 → (y j).natDegree≤n → False from this _ x h t le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y s v u
    have g := Ideal.mem_map_of_mem (MvPolynomial.map Polynomial.constantCoeff) s
    rw [map_ideal,a] at g
    simp only [map_sum,map_mul,MvPolynomial.map_C] at g
    have e := Fintype.linearIndependent_iff.mp b (fun i => Polynomial.constantCoeff (y i))
      (linear_membership.mp g)
    choose z w using fun i => Polynomial.X_dvd_iff.mpr
      (show (y i).coeff 0=0 from e i)
    have g' : (∑ i,C (z i)*p i)∈ideal U := by
      apply arc_saturated a f
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc,← map_mul,← w]
      exact s
    have r : z j≠0 := by intro e; exact v (by rw [w,e,mul_zero])
    rw [w,Polynomial.natDegree_X_mul r] at u
    exact ih _ u z g' r le_rfl

variable {K : Type} [Field K] [Algebra ArcRing K] [IsFractionRing ArcRing K]

theorem independent_generic (a : Polynomial.constantCoeff.mapMatrix U=D)
    (f : Finite {Y // critical D Y})
    (b : LinearIndependent ℂ (fun i => cl D (MvPolynomial.map Polynomial.constantCoeff (p i)))) :
    LinearIndependent K (fun i => cl ((algebraMap ArcRing K).mapMatrix U)
      (MvPolynomial.map (algebraMap ArcRing K) (p i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e j
  obtain ⟨d,t⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ArcRing) c
  choose x w using t
  let φ := algebraMap ArcRing K
  have l (i) : φ (x i)=φ d*c i := by rw [show φ (x i)=_ from w i,Algebra.smul_def]
  have u := (ideal (φ.mapMatrix U)).mul_mem_left (C (φ d)) (linear_membership.mpr e)
  have v : MvPolynomial.map φ (∑ i,C (x i)*p i)∈ideal (φ.mapMatrix U) := by
    simp only [map_sum,map_mul,map_C,l,mul_assoc]
    rw [Finset.mul_sum] at u
    exact u
  obtain ⟨r,z,h⟩ := clear_ideal (K:=K) v
  rw [Finset.mul_sum] at h
  simp_rw [← mul_assoc,← map_mul] at h
  have t := (mul_eq_zero.mp (independent_lifts a f b (fun i => r*x i) h j)).resolve_left z
  have n : φ d≠0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero d.property)
  exact (mul_eq_zero.mp ((l j).symm.trans (by rw [t,map_zero]))).resolve_left n

end Pole

end SP03.Series.Gauge.Plane
end

