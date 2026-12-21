module
public import SP03.GaugeLinear

/-! The denominator of the frame solve is a unit at *every* point
over independent data. Clear the chosen minor before specialization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

def discriminant (h : r ≤ m) (U Z : Mat m R) : R :=
  let E := incl h R
  let J := -Matrix.J (Fin m) R
  let C := Eᵀ * Z * E
  let d := C.det
  let A := Z * E * C.adjugate
  let B := d • (Zᵀ * E)
  let D := E * C.adjugate
  (operator J (d^2 • U) (d^2 • (E*Eᵀ)) (Bᵀ*B) (Aᵀ*A)
    (-((d • E)ᵀ*J*((U-Z)*B))) (-(Dᵀ*J*((U-Z)ᵀ*A)))).det

theorem natural {R' : Type} [CommRing R'] (f : R →+* R') (h : r ≤ m) (U Z : Mat m R) :
    f (discriminant h U Z)=discriminant h (U.map f) (Z.map f) := by
  have p {ι κ : Type} (X : Matrix ι κ R) (a : R) :
      (a • X).map f = f a • (X.map f) := by
    ext
    simp
  have j : (-Matrix.J (Fin m) R).map f = -Matrix.J (Fin m) R' := by
    ext i k
    cases i <;> cases k <;> simp [Matrix.J,Matrix.one_apply,apply_ite f]
  have u : (incl h R).map f = incl h R' := by
    ext
    simp [incl,apply_ite f]
  have q (C : Sq r R) : C.adjugate.map f=(C.map f).adjugate := f.map_adjugate C
  have t (C : Sq r R) : f C.det=(C.map f).det := f.map_det C
  unfold discriminant
  dsimp only
  rw [RingHom.map_det]
  change Matrix.det (Matrix.map _ f) = _
  simp only [map_operator,Matrix.map_mul,p,q,t,u,j,Matrix.transpose_map,map_pow,
    Matrix.map_neg f (map_neg f),Matrix.map_sub f (map_sub f)]

theorem adj (C : Sq r ℂ) (c : IsUnit C.det) : C.adjugate=C.det • C⁻¹ := by
  calc
    C.adjugate = (C.adjugate*C)*C⁻¹ := by rw [Matrix.mul_assoc,mul_nonsing_inv _ c,mul_one]
    _ = _ := by rw [adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

variable {U Z : ComplexMat m} {A B : Thin m r}

theorem formula {h : r ≤ m} (x : Chart (incl h ℂ) Z A B) (U : ComplexMat m) :
    discriminant h U Z =
      ((Bᵀ*incl h ℂ).det^2)^Fintype.card (Row m r) *
      (H (incl h ℂ) U (Bᵀ*B) (Aᵀ*A)
      (mult (incl h ℂ) ((U-Z)*B)) (mult (dual (incl h ℂ) B) ((U-Z)ᵀ*A))).det := by
  have l := x.left
  have b := x.right
  rw [first,x.corner] at l
  unfold second at b
  unfold discriminant
  dsimp only
  rw [x.corner,adj _ x.reg,Matrix.mul_smul,Matrix.mul_smul,l,b]
  unfold H mult dual std
  rw [← Matrix.det_smul,← scale]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two,smul_neg]

theorem reference_regular (h : r ≤ m) :
    discriminant h (reference h ℂ) (reference h ℂ) ≠ 0 := by
  let E := incl h ℂ
  have u : Eᵀ*E = 1 := orth h
  have x : Chart (incl h ℂ) (reference h ℂ) E E :=
    ⟨(projection h).symm,u,by rw [show Eᵀ*incl h ℂ=1 from u,det_one]; exact isUnit_one⟩
  rw [formula x,show incl h ℂ=E from rfl,u,← projection h]
  simpa only [sub_self,transpose_zero,Matrix.zero_mul,mult,Matrix.mul_zero,neg_zero,det_one,
    one_pow,one_mul] using isUnit_iff_ne_zero.mp (regular_ref u)


theorem generic_discriminant (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U))
    (c : central U Z) (e : Z.rank=r) : discriminant h U Z ≠ 0 := by
  obtain ⟨φ,g⟩ := embed_data a
  let W : Mat m (Probe m) := of fun i j => MvPolynomial.X (i,j)
  let V : Mat m (Probe m) := of fun i j => MvPolynomial.C (dataVar m (i,j))
  have t (ψ : DataField m →+* ℂ) (X Y : ComplexMat m)
      (d : ∀ i, ψ (dataVar m i)=flat X i) :
      readAt ψ Y (discriminant h V W)=discriminant h X Y := by
    rw [natural,show V.map (readAt ψ Y)=X from Matrix.ext fun i j =>
        (read_const ψ Y _).trans (d (i,j)),
      show W.map (readAt ψ Y)=Y from Matrix.ext fun i j => read_var ψ Y (i,j)]
  obtain ⟨P,Q,u,z,g₀,u₁,_,z₁,l⟩ :=
    centre_path c (reference_central h) (e.trans (reference_rank h ℂ).symm)
  have pol : PolyFn (fun x => discriminant h (P x) (Q x)) := by
    choose M s using u
    choose N v using z
    refine ⟨discriminant h (of M) (of N),fun x => ?_⟩
    have b : (of M).map (Polynomial.evalRingHom x)=P x := Matrix.ext fun i j => s i j x
    have w : (of N).map (Polynomial.evalRingHom x)=Q x := Matrix.ext fun i j => v i j x
    exact (natural (Polynomial.evalRingHom x) h (of M) (of N)).trans (by rw [b,w])
  have n : discriminant h (P 1) (Q 1) ≠ 0 := by rw [u₁,z₁]; exact reference_regular h
  have ip : ∀ i, PolyFn fun x => flat (P x) i := fun i => u i.1 i.2
  obtain ⟨x,ax,nx⟩ := (independent_infinite ip (by rwa [g₀])).exists_notMem_finite
    (pol.finite_zero n)
  obtain ⟨ψ,d⟩ := embed_data ax
  intro w
  exact nx ((t ψ (P x) (Q x) d).symm.trans (probe_vanishes a g c ((t φ U Z g).trans w)
    (l x).1 (l x).2.symm ψ d))

theorem generic_regular {h : r ≤ m} (a : AlgebraicIndependent ℚ (flat U))
    (c : central U Z) (x : Chart (incl h ℂ) Z A B) :
    IsUnit (H (incl h ℂ) U (Bᵀ*B) (Aᵀ*A) (mult (incl h ℂ) ((U-Z)*B))
        (mult (dual (incl h ℂ) B) ((U-Z)ᵀ*A))).det := by
  have t := generic_discriminant h a c x.rank
  rw [formula x] at t
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul t)

end SP03.Series.Gauge
end
