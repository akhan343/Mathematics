module
public import SP03.SymSpectrumFactor

/-! Apply the common polynomial selector to both integral squared
spectral operators. The intertwining identity is preserved exactly. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix Polynomial PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {m p : ℕ} [Fact p.Prime]

section
variable {R S : Type} [CommRing R] [CommRing S] {A B Z : Mat m R}

theorem eval_link (h : A * Z = Z * B) (f : R[X]) :
    aeval A f * Z = Z * aeval B f := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
  | add _ _ x y => rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,x,y]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval B),aeval_X,aeval_X,Matrix.mul_assoc,
        h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem eval_sym (h : Aᵀ=A) (f : R[X]) : (aeval A f)ᵀ = aeval A f := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C,Algebra.algebraMap_eq_smul_one,transpose_smul,transpose_one]
  | add _ _ x y => rw [map_add,transpose_add,x,y]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,transpose_mul,h,ih]
    exact (eval_link (A:=A) (Z:=A) (B:=A) rfl _).symm

theorem eval_map (φ : R →+* S) (A : Mat m R) (f : R[X]) :
    φ.mapMatrix (aeval A f) = aeval (φ.mapMatrix A) (f.map φ) := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C,aeval_C,aeval_C,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,scale_map,map_one]
  | add _ _ x y => rw [Polynomial.map_add,map_add,map_add,map_add,x,y]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,map_mul,map_mul (aeval (φ.mapMatrix A)),
      aeval_X,aeval_X,map_mul,ih]

theorem annihilate {f g : R[X]} (n : aeval A f = 0) (d : f ∣ g) : aeval A g = 0 := by
  obtain ⟨a,rfl⟩ := d
  rw [map_mul,n,Matrix.zero_mul]

theorem square_comm (h : A * Z = -(Z * A)) : A^2 * Z = Z * A^2 := by
  rw [pow_two,Matrix.mul_assoc,h,Matrix.mul_neg,← Matrix.mul_assoc,h,neg_mul,neg_neg,
    Matrix.mul_assoc]

theorem square_link (h : A * Z = Z * B) : A^2 * Z = Z * B^2 := by
  rw [pow_two,pow_two,Matrix.mul_assoc,h,← Matrix.mul_assoc,h,Matrix.mul_assoc]

end

variable {N M : Mat m (O p)}

theorem selector_at {g f a s : (O p)[X]} {n : ℕ} (z : aeval (N^2) g = 0)
    (red_s : s.map (red p) = X^n) (idem : g ∣ f*f-f) (unit : g ∣ a*X*f-f)
    (kill : g ∣ s*(1-f)) :
    let P := aeval (N^2) f
    P * P = P ∧ Part ((red p).mapMatrix N) ((red p).mapMatrix P) := by
  have i := annihilate z idem
  rw [map_sub,map_mul,sub_eq_zero] at i
  have b := annihilate z unit
  rw [map_sub,map_mul,map_mul,aeval_X,sub_eq_zero,pow_two,← Matrix.mul_assoc] at b
  have l := annihilate z kill
  rw [map_mul,map_sub,map_one] at l
  have e := eval_link (A:=N^2) (B:=N^2) (Z:=N)
    (by rw [pow_two,Matrix.mul_assoc]) f
  refine ⟨i,?_,⟨(red p).mapMatrix (aeval (N^2) a * N),?_⟩,⟨2*n,?_⟩⟩
  · rw [← map_mul,← map_mul,e]
  · rw [← map_mul,← map_mul]
    simpa only [pow_two] using congrArg (red p).mapMatrix b
  · have k := congrArg (red p).mapMatrix l
    rw [map_mul,map_sub,map_one,map_zero,eval_map,red_s,map_pow,aeval_X,map_pow] at k
    rwa [pow_mul]

/-- Matching integral projectors onto the invertible part of the
two leading spectral operators, with nilpotent complements. -/
theorem projectors {Z : Mat m (O p)}
    (symN : Nᵀ=N) (symM : Mᵀ=M)
    (antiN : N * J₀ m (O p) = -(J₀ m (O p) * N))
    (antiM : M * J₀ m (O p) = -(J₀ m (O p) * M))
    (link : N * Z = Z * M) :
    ∃ P Q, Joint Z P Q ∧ Part ((red p).mapMatrix N) ((red p).mapMatrix P) ∧
      Part ((red p).mapMatrix M) ((red p).mapMatrix Q) := by
  let g := (N^2).charpoly * (M^2).charpoly
  have n : aeval (N^2) g = 0 := by
    rw [show g = _ from rfl,map_mul,Matrix.aeval_self_charpoly,Matrix.zero_mul]
  have m : aeval (M^2) g = 0 := by
    rw [show g = _ from rfl,map_mul,Matrix.aeval_self_charpoly,Matrix.mul_zero]
  obtain ⟨f,a,s,d,w,x,y,z⟩ := selector ((Matrix.charpoly_monic (N^2)).mul
    (Matrix.charpoly_monic (M^2)))
  obtain ⟨i,k⟩ := selector_at n w x y z
  obtain ⟨j,l⟩ := selector_at m w x y z
  refine ⟨aeval (N^2) f,aeval (M^2) f,⟨?_,?_,i,j,eval_link (square_comm antiN) f,
    eval_link (square_comm antiM) f,eval_link (square_link link) f⟩,k,l⟩
  · exact eval_sym (by rw [transpose_pow,symN]) _
  · exact eval_sym (by rw [transpose_pow,symM]) _

theorem normalized_projectors {U Z : Mat m (O p)} {t : O p} {V : Mat m ℂ_[p]}
    (h : Normalized U Z t V) :
    let D := (red p).mapMatrix U
    let Y := (red p).mapMatrix Z
    ∃ P Q, Joint Z P Q ∧ Part (spectral D Y) ((red p).mapMatrix P) ∧
      Part (spectral Dᵀ Yᵀ) ((red p).mapMatrix Q) := by
  have b := balanced h
  obtain ⟨P,Q,j,n,m⟩ := projectors (b.sym h.ne) (b.rev.sym h.ne) (b.anti h.ne)
    (b.rev.anti h.ne) (b.intertwine h.ne)
  rw [spectral_map] at n
  rw [spectral_map,map_tr,map_tr] at m
  exact ⟨P,Q,j,n,m⟩

#print axioms projectors
#print axioms normalized_projectors
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
