module
public import SP03.SymTraceSpectral

/-! The two spectral operators of a normalized pole, and integral
orthogonal projections matching on the pole. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {m p : ℕ} [Fact p.Prime]

section
variable {R S : Type} [CommRing R] [CommRing S] {U Z P Q : Mat m R}

structure Joint (Z P Q : Mat m R) : Prop where
  ps : Pᵀ = P
  qs : Qᵀ = Q
  pi : P * P = P
  qi : Q * Q = Q
  pj : P * J₀ m R = J₀ m R * P
  qj : Q * J₀ m R = J₀ m R * Q
  matchZ : P * Z = Z * Q

theorem Joint.full (Z : Mat m R) : Joint Z 1 1 :=
  ⟨transpose_one,transpose_one,one_mul _,one_mul _,by simp,by simp,by simp⟩

theorem Joint.rev (h : Joint Z P Q) : Joint Zᵀ Q P := by
  have e := congrArg Matrix.transpose h.matchZ
  rw [transpose_mul,transpose_mul,h.ps,h.qs] at e
  exact ⟨h.qs,h.ps,h.qi,h.pi,h.qj,h.pj,e.symm⟩

theorem Joint.map (h : Joint Z P Q) (f : R →+* S) :
    Joint (f.mapMatrix Z) (f.mapMatrix P) (f.mapMatrix Q) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← map_tr,h.ps]
  · rw [← map_tr,h.qs]
  · rw [← map_mul,h.pi]
  · rw [← map_mul,h.qi]
  · rw [← map_j f,← map_mul,← map_mul,h.pj]
  · rw [← map_j f,← map_mul,← map_mul,h.qj]
  · rw [← map_mul,← map_mul,h.matchZ]

theorem Joint.compl (h : Joint Z P Q) : Joint Z (1-P) (1-Q) := by
  constructor
  · rw [transpose_sub,transpose_one,h.ps]
  · rw [transpose_sub,transpose_one,h.qs]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.pi,sub_self,sub_zero]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.qi,sub_self,sub_zero]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.pj]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.qj]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.matchZ]

theorem Joint.gram (h : Joint Z P Q) :
    P * (Z * Zᵀ) = (Z * Zᵀ) * P := by
  rw [← Matrix.mul_assoc,h.matchZ,Matrix.mul_assoc,h.rev.matchZ,Matrix.mul_assoc]

theorem Joint.gram_eq (h : Joint Z P Q) :
    (P*Z) * (P*Z)ᵀ = P * (Z*Zᵀ) := by
  rw [transpose_mul,h.ps,← Matrix.mul_assoc,Matrix.mul_assoc P Z,h.gram,
    Matrix.mul_assoc,h.pi]

theorem Joint.cubic (h : Joint Z P Q) :
    (P*Z) * (P*Z)ᵀ * (P*Z) = P * (Z * Zᵀ * Z) := by
  rw [h.gram_eq,← Matrix.mul_assoc,h.gram,Matrix.mul_assoc (Z*Zᵀ),h.pi,
    ← h.gram,Matrix.mul_assoc]

theorem Joint.isotropic {t : R} (h : Joint Z P Q)
    (w : Zᵀ * J₀ m R * Z = (t*t) • J₀ m R) :
    (P*Z)ᵀ * J₀ m R * (P*Z) = (t*t) • (Q * J₀ m R) := by
  rw [h.matchZ,transpose_mul,h.qs,Matrix.mul_assoc Q,← Matrix.mul_assoc,
    Matrix.mul_assoc Q,w,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,← h.qj,
    ← Matrix.mul_assoc,h.qi]

theorem spectral_map (f : R →+* S) :
    f.mapMatrix (spectral U Z) = spectral (f.mapMatrix U) (f.mapMatrix Z) := by
  simp only [spectral,map_add,map_mul,map_tr,map_j]

theorem balance {t : R}
    (e : ((t • Uᵀ - Zᵀ)ᵀ * Zᵀ * J₀ m R)ᵀ = -((t • Uᵀ - Zᵀ)ᵀ * Zᵀ * J₀ m R)) :
    Z * Zᵀ + J₀ m R * (Z * Zᵀ) * J₀ m R = t • spectral U Z := by
  rw [transpose_sub,transpose_smul,transpose_transpose,transpose_transpose,
    transpose_mul,transpose_mul,transpose_transpose,jtr,neg_mul,neg_inj] at e
  have a := congrArg (J₀ m R * ·) e
  rw [← Matrix.mul_assoc,jsq,neg_mul,Matrix.one_mul] at a
  simp only [transpose_sub,transpose_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul] at a
  simp only [spectral,smul_add,Matrix.mul_assoc] at a ⊢
  linear_combination (norm := abel) a

structure Balanced (U Z : Mat m R) (t : R) : Prop where
  symp : Zᵀ * J₀ m R * Z = (t*t) • J₀ m R
  co : Z * J₀ m R * Zᵀ = (t*t) • J₀ m R
  left : Z * Zᵀ + J₀ m R * (Z * Zᵀ) * J₀ m R = t • spectral U Z
  right : Zᵀ * Z + J₀ m R * (Zᵀ * Z) * J₀ m R = t • spectral Uᵀ Zᵀ

theorem Balanced.rev {t : R} (h : Balanced U Z t) : Balanced Uᵀ Zᵀ t :=
  ⟨by rw [transpose_transpose,h.co],by rw [transpose_transpose,h.symp],
   by rw [transpose_transpose,h.right],by rw [transpose_transpose,transpose_transpose,h.left]⟩

variable [IsDomain R] {t : R}

theorem Balanced.sym (h : Balanced U Z t) (nt : t ≠ 0) :
    (spectral U Z)ᵀ = spectral U Z := by
  apply smul_right_injective _ nt
  change t • (spectral U Z)ᵀ = t • spectral U Z
  rw [← transpose_smul,← h.left]
  simp only [transpose_add,transpose_mul,transpose_transpose,jtr,neg_mul,mul_neg,
    neg_neg,Matrix.mul_assoc]

theorem Balanced.anti (h : Balanced U Z t) (nt : t ≠ 0) :
    spectral U Z * J₀ m R = -(J₀ m R * spectral U Z) := by
  apply smul_right_injective _ nt
  change t • (spectral U Z * J₀ m R) = t • -(J₀ m R * spectral U Z)
  rw [← Matrix.smul_mul,smul_neg,← Matrix.mul_smul,← h.left,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_assoc (J₀ m R * _),jsq,
    ← Matrix.mul_assoc (J₀ m R) (J₀ m R * _),← Matrix.mul_assoc (J₀ m R) (J₀ m R),jsq]
  simp only [neg_mul,Matrix.one_mul,mul_neg,Matrix.mul_one]
  abel

theorem Balanced.intertwine (h : Balanced U Z t) (nt : t ≠ 0) :
    spectral U Z * Z = Z * spectral Uᵀ Zᵀ := by
  apply smul_right_injective _ nt
  change t • (spectral U Z * Z) = t • (Z * spectral Uᵀ Zᵀ)
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← h.left,← h.right,Matrix.add_mul,Matrix.mul_add]
  rw [Matrix.mul_assoc (J₀ m R * _),Matrix.mul_assoc (J₀ m R),Matrix.mul_assoc Z Zᵀ,
    Matrix.mul_assoc Z Zᵀ,← Matrix.mul_assoc Zᵀ,h.symp]
  rw [← Matrix.mul_assoc Z (J₀ m R * _),← Matrix.mul_assoc Z (J₀ m R),
    ← Matrix.mul_assoc (Z * J₀ m R),h.co]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

omit [IsDomain R] in
theorem Joint.balance {t : R} (j : Joint Z P Q) (h : Balanced U Z t) :
    (P*Z)*(P*Z)ᵀ + J₀ m R * ((P*Z)*(P*Z)ᵀ) * J₀ m R =
      t • (P * spectral U Z) := by
  rw [j.gram_eq,← Matrix.mul_smul,← h.left,Matrix.mul_add]
  simp only [← Matrix.mul_assoc,← j.pj]

theorem Joint.spectral_comm (j : Joint Z P Q) (h : Balanced U Z t) (nt : t ≠ 0) :
    P * spectral U Z = spectral U Z * P := by
  apply smul_right_injective _ nt
  change t • (P * spectral U Z) = t • (spectral U Z * P)
  rw [← Matrix.mul_smul,← Matrix.smul_mul,← h.left,Matrix.mul_add,Matrix.add_mul,j.gram]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,j.pj,Matrix.mul_assoc (J₀ m R) P,j.gram]
  simp only [Matrix.mul_assoc,j.pj]
end

variable {U Z : Mat m (O p)} {t : O p} {X : Mat m ℂ_[p]}

theorem balanced (h : Normalized U Z t X) : Balanced U Z t := by
  have c : critical ((inc p).mapMatrix U) X :=
    polynomial_system.mpr (Series.Gauge.Plane.Pole.Compress.split
      (isUnit_iff_ne_zero.mpr two_ne_zero) h.crit)
  have a := scaled c h.scale
  have b := scaled (D:=Uᵀ) (Y:=Zᵀ) (t:=t) (Series.transpose_branch c)
    (by rw [map_tr,h.scale,transpose_smul])
  exact ⟨a.1,by simpa only [transpose_transpose] using b.1,balance b.2,
    balance (by simpa only [transpose_transpose] using a.2)⟩

#print axioms balanced
#print axioms Balanced.intertwine
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
