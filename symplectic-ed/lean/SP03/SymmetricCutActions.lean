module
public import SP03.SymmetricCutFixed
public import SP03.FourSplitThirtyTwo

/-! Three commuting involutions of the full critical algebra. Substitutions are checked before passing to the radical. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open MvPolynomial Triple
abbrev A (x : Params) := AlgebraAt (data x)
abbrev alg (x : Params) := algebraMap ℂ (A x)
abbrev coord (x : Params) (i j : I) : A x := Ideal.Quotient.mk (ideal (data x)) (X (i,j))
def Z (x : Params) : Mat 4 (A x) := Matrix.of (coord x)
def U (x : Params) : Mat 4 (A x) := (alg x).mapMatrix (data x)
variable {x : Params}

theorem point (x : Params) : eqs (U x) (Z x)=0 := by
  let q := Ideal.Quotient.mk (ideal (data x))
  change eqs (q.mapMatrix (constMat (data x))) (q.mapMatrix (generic 4 ℂ))=0
  rw [← eqs_map]
  ext i j
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,j),rfl⟩)

def pull {f : ℂ →+* A x} {Y : Mat 4 (A x)} (h : eqs (f.mapMatrix (data x)) Y=0) :
    A x →+* A x := by
  let t := eval₂Hom f (PrimeFiber.entries Y)
  apply Ideal.Quotient.lift (ideal (data x)) t
  suffices s : ideal (data x) ≤ RingHom.ker t from fun _ v => s v
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker]
  change t.mapMatrix (eqs (constMat (data x)) (generic 4 ℂ)) i.1 i.2 = 0
  unfold t
  rw [eqs_map,sub_generic,sub_const,h]; rfl

theorem pull_coord {f : ℂ →+* A x} {Y : Mat 4 (A x)} (h : eqs (f.mapMatrix (data x)) Y=0)
    (i j) : pull h (coord x i j) = Y i j :=
  eval₂Hom_X' f (PrimeFiber.entries Y) (i,j)
theorem pull_alg {f : ℂ →+* A x} {Y : Mat 4 (A x)} (h : eqs (f.mapMatrix (data x)) Y=0)
    (z : ℂ) : pull h (alg x z)=f z := eval₂Hom_C f (PrimeFiber.entries Y) z

theorem on_coords {f g : A x →+* A x}
    (c : ∀ z, f (alg x z)=g (alg x z)) (t : ∀ i j, f (coord x i j)=g (coord x i j)) :
    f = g := by
  let q := Ideal.Quotient.mk (ideal (data x))
  have k : f.comp q = g.comp q := by
    apply MvPolynomial.ringHom_ext
    · exact c
    exact fun u => t u.1 u.2
  apply RingHom.ext
  intro v
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective v
  exact DFunLike.congr_fun k p

theorem transposed (x : Params) : eqs ((alg x).mapMatrix (data x)) (Z x)ᵀ=0 := by
  have u : IsUnit (2 : A x) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).map (alg x)
  have k := Compress.transpose_equations u (point x)
  have t : (U x)ᵀ = U x := congrArg (alg x).mapMatrix (transpose_data x)
  rw [t] at k
  exact k

def tau (x : Params) : A x →ₐ[ℂ] A x :=
  { pull (transposed x) with commutes' := pull_alg (transposed x) }
theorem tau_coord (i j : I) : tau x (coord x i j) = coord x j i := pull_coord (transposed x) i j

abbrev eps : I → ℂ := parity ℂ
abbrev sg : I → ℂ := Odd.Split.sg
abbrev sigma (x : Params) := (sign x).flip

theorem sg2 (i : I) : sg i * sg i = 1 := (sign (fun _ => 0)).sq i
theorem eps2 (i : I) : eps i * eps i = 1 := FourSplit.eps2 i
theorem sigma_coord (i j : I) :
    sigma x (coord x i j) = alg x (sg i)*coord x i j*alg x (sg j) := by
  change Odd.Signs.cls _ ((sign x).subst (X (i,j)))=_
  rw [Odd.Signs.subst,aeval_X,PrimeFiber.entries,Odd.Signs.entry,map_mul,map_mul]
  rfl

theorem mirror_data (x : Params) : mirror (data x)=data x := by
  have zero : ∀ i j, slot (.inl i) (.inr j)=none ∧ slot (.inr i) (.inl j)=none := by decide +kernel
  ext i j
  rw [mirror,mul_diagonal,diagonal_mul]
  cases i <;> cases j <;> simp [data,parity,fun i j => (zero i j).1,fun i j => (zero i j).2]

theorem reflected (x : Params) : eqs ((alg x).mapMatrix (data x)) (mirror (Z x))=0 := by
  have plus (B C : Mat 4 (A x)) : mirror (B+C)=mirror B+mirror C := by
    simp [mirror,Matrix.mul_add,Matrix.add_mul]
  have minus (B C : Mat 4 (A x)) : mirror (B-C)=mirror B-mirror C := by
    simp [mirror,Matrix.mul_sub,Matrix.sub_mul]
  have z : mirror (0 : Mat 4 (A x))=0 := by simp [mirror]
  have u : mirror (U x)=U x := by rw [U,← mirror_map,mirror_data]
  have h := congrArg mirror (point x)
  simp only [eqs,plus,minus,mirror_tr,mirror_mul,mirror_j,u,z] at h
  change eqs (U x) _=0
  unfold eqs
  simp only [Matrix.neg_mul,Matrix.mul_neg,transpose_neg,neg_neg] at h ⊢
  exact neg_eq_zero.mp (by convert h using 1; abel)

def mu (x : Params) : A x →ₐ[ℂ] A x :=
  { pull (reflected x) with commutes' := pull_alg (reflected x) }
theorem mu_coord (i j : I) :
    mu x (coord x i j)=alg x (eps i)*coord x i j*alg x (eps j) := by
  have h (k : I) : alg x (eps k) = parity (A x) k := by cases k <;> simp [eps,parity]
  change pull (reflected x) (coord x i j)=_
  rw [pull_coord,mirror,mul_diagonal,diagonal_mul,h,h]; rfl

theorem sigma_alg (z : ℂ) : sigma x (alg x z)=alg x z := (sigma x).commutes z
theorem mu_alg (z : ℂ) : mu x (alg x z)=alg x z := (mu x).commutes z
theorem tau_alg (z : ℂ) : tau x (alg x z)=alg x z := (tau x).commutes z
theorem tau2 (y : A x) : tau x (tau x y)=y := by
  have t : (tau x).toRingHom.comp (tau x).toRingHom=RingHom.id (A x) := by
    apply on_coords
    · intro z; exact (congrArg (tau x) (tau_alg z)).trans (tau_alg z)
    intro i j; exact (congrArg (tau x) (tau_coord i j)).trans (tau_coord j i)
  exact DFunLike.congr_fun t y

theorem mu2 (y : A x) : mu x (mu x y)=y := by
  have e : (mu x).toRingHom.comp (mu x).toRingHom=RingHom.id (A x) := by
    apply on_coords
    · intro z; exact (congrArg (mu x) (mu_alg z)).trans (mu_alg z)
    intro i j
    change mu x (mu x (coord x i j))=coord x i j
    rw [mu_coord,map_mul,map_mul,mu_alg,mu_alg,mu_coord]
    calc
      _ = alg x (eps i * eps i) * coord x i j * alg x (eps j * eps j) := by
        simp only [map_mul]; ring
      _ = _ := by rw [eps2,eps2,map_one,one_mul,mul_one]
  exact DFunLike.congr_fun e y

theorem commute {B C : A x →ₐ[ℂ] A x}
    (t : ∀ i j, B (C (coord x i j))=C (B (coord x i j))) (y : A x) :
    B (C y)=C (B y) := by
  have e : B.toRingHom.comp C.toRingHom=C.toRingHom.comp B.toRingHom := by
    apply on_coords
    · intro z
      change B (C (algebraMap ℂ _ z)) = C (B (algebraMap ℂ _ z))
      rw [C.commutes,B.commutes,C.commutes]
    exact t
  exact DFunLike.congr_fun e y

theorem tau_sigma (y : A x) : tau x (sigma x y)=sigma x (tau x y) := by
  apply commute _ y
  intro i j
  rw [sigma_coord,map_mul,map_mul,tau_alg,tau_alg,tau_coord,sigma_coord]
  ring

theorem tau_mu (y : A x) : tau x (mu x y)=mu x (tau x y) := by
  apply commute _ y
  intro i j
  rw [mu_coord,map_mul,map_mul,tau_alg,tau_alg,tau_coord,mu_coord]
  ring

theorem mu_sigma (y : A x) : mu x (sigma x y)=sigma x (mu x y) := by
  apply commute _ y
  intro i j
  simp only [sigma_coord,mu_coord,map_mul,mu_alg,sigma_alg]
  ring

end SP03.SymmetricCut
end
