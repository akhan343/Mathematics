module
public import SP03.SymSpectrumJoint
public import SP03.SymAdaptPole

/-! The maximal-rank argument can be run on any matching summand
of a normalized pole once the two half-rank equalities are established. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {m p : ℕ} [Fact p.Prime]

section
variable {R : Type} [CommRing R] {U Z P Q : Mat m R}

theorem Joint.compressed (j : Joint Z P Q) (U : Mat m R) :
    spectral (P*U*Q) (P*Z) = P * spectral U Z * P := by
  have a : P * Z * Q = P * Z := by rw [j.matchZ,Matrix.mul_assoc,j.qi]
  simp only [spectral,Matrix.mul_add,Matrix.add_mul,transpose_mul,j.ps,j.qs]
  rw [← Matrix.mul_assoc (P*Z) Q,a]
  simp only [← Matrix.mul_assoc]
  rw [← j.pj]
  rw [Matrix.mul_assoc _ Q Zᵀ,j.rev.matchZ]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ P P,j.pi,Matrix.mul_assoc _ P (J₀ m R),j.pj,← Matrix.mul_assoc]

theorem Joint.compressed_sym (j : Joint Z P Q) (h : (spectral U Z)ᵀ = spectral U Z) :
    (spectral (P*U*Q) (P*Z))ᵀ = spectral (P*U*Q) (P*Z) := by
  rw [j.compressed,transpose_mul,transpose_mul,j.ps,h,Matrix.mul_assoc]

theorem Joint.comm_error {t : R} (j : Joint Z P Q) (h : Balanced U Z t) :
    ∃ E, J₀ m R * (P*Z*(P*Z)ᵀ) - P*Z*(P*Z)ᵀ*J₀ m R = t • E := by
  refine ⟨J₀ m R * (P * spectral U Z),?_⟩
  rw [← Matrix.mul_smul,← j.balance h,Matrix.mul_add,
    ← Matrix.mul_assoc (J₀ m R) (J₀ m R * _),← Matrix.mul_assoc (J₀ m R) (J₀ m R),
    jsq,neg_mul,Matrix.one_mul,neg_mul,sub_eq_add_neg]

theorem Joint.action (j : Joint Z P Q) (is : Zᵀ * J₀ m R * Z = 0)
    (comm : P * spectral U Z = spectral U Z * P) :
    P * (Z * Uᵀ * Z) = (P*Z) * Uᵀ * (P*Z) := by
  rw [Matrix.mul_assoc P Z Uᵀ,Matrix.mul_assoc P (Z*Uᵀ),j.matchZ,← Matrix.mul_assoc (Z*Uᵀ),
    ← spectral_action (D:=U) is,Matrix.mul_assoc (spectral U Z),← j.matchZ,
    ← Matrix.mul_assoc (spectral U Z),← comm,Matrix.mul_assoc P (spectral U Z),← Matrix.mul_assoc P P,j.pi]
end

variable {U Z P Q : Mat m (O p)} {t : O p} {X : Mat m ℂ_[p]}

theorem reduced_sym (h : Normalized U Z t X) :
    (spectral ((red p).mapMatrix U) ((red p).mapMatrix Z))ᵀ =
      spectral ((red p).mapMatrix U) ((red p).mapMatrix Z) := by
  rw [← spectral_map,← map_tr,(balanced h).sym h.ne]

theorem reduced_anti (h : Normalized U Z t X) :
    spectral ((red p).mapMatrix U) ((red p).mapMatrix Z) * J₀ m (k p) =
      -(J₀ m (k p) * spectral ((red p).mapMatrix U) ((red p).mapMatrix Z)) := by
  rw [← spectral_map,← map_j (red p),← map_mul,← map_mul,(balanced h).anti h.ne,map_neg]

theorem Joint.pole (j : Joint Z P Q) (h : Normalized U Z t X) :
    Adapt.Pole ((red p).mapMatrix U) t (P*Z) P Q := by
  have b := balanced h
  have g := j.map (red p)
  have e : (P * Z)ᵀ = Q * Zᵀ := by rw [j.matchZ,transpose_mul,j.qs]
  refine ⟨h.ne,h.small,j.ps,j.qs,j.pi,j.qi,j.pj,j.qj,
    by rw [← Matrix.mul_assoc,j.pi],by rw [j.matchZ,Matrix.mul_assoc,j.qi],j.isotropic b.symp,
    ?_,j.comm_error b,?_,?_,?_,?_⟩
  · have w := j.rev.isotropic b.rev.symp
    rw [← e,transpose_transpose] at w
    exact w
  · have w := j.rev.comm_error b.rev
    rw [← e,transpose_transpose] at w
    exact w
  · rw [j.cubic,normalized_cubic h,Matrix.mul_smul]
    refine ⟨_,rfl,?_⟩
    have f := congrArg (red p).mapMatrix (j.spectral_comm b h.ne)
    rw [map_mul,map_mul,spectral_map] at f
    rw [map_mul,map_sub,map_add,scale_map,scale_map,map_mul (red p) t t,h.small,zero_mul,zero_smul,
      zero_smul,add_zero,sub_zero,map_mul,map_mul,map_tr,map_mul]
    exact g.action (leading_both h).1.1 f
  · dsimp only
    rw [map_mul]
    exact g.compressed_sym (reduced_sym h)
  · dsimp only
    rw [transpose_mul,transpose_mul,g.ps,g.qs,← Matrix.mul_assoc,← map_tr (red p) (P*Z),e,map_mul,map_tr]
    apply g.rev.compressed_sym
    have f := congrArg (red p).mapMatrix (b.rev.sym h.ne)
    rwa [map_tr,spectral_map,map_tr,map_tr] at f

#print axioms Joint.pole
theorem Joint.error_formula {R : Type} [CommRing R] [IsDomain R] {U Z P Q : Mat m R} {t : R}
    (j : Joint Z P Q) (h : Balanced U Z t) (nt : t ≠ 0) :
    J₀ m R * (P*Z*(P*Z)ᵀ) - P*Z*(P*Z)ᵀ*J₀ m R =
      t • (J₀ m R * spectral (P*U*Q) (P*Z)) := by
  rw [j.compressed,j.spectral_comm h nt,Matrix.mul_assoc (spectral U Z),j.pi,
    ← j.spectral_comm h nt,← Matrix.mul_smul,← j.balance h,Matrix.mul_add,
    ← Matrix.mul_assoc (J₀ m R) (J₀ m R * _),← Matrix.mul_assoc (J₀ m R) (J₀ m R),
    jsq,neg_mul,Matrix.one_mul,neg_mul,sub_eq_add_neg]

theorem Joint.error_left (j : Joint Z P Q) (h : Normalized U Z t X) :
    J₀ m (O p) * (P*Z*(P*Z)ᵀ) - P*Z*(P*Z)ᵀ*J₀ m (O p) =
      t • (J₀ m (O p) * spectral (P*U*Q) (P*Z)) :=
  j.error_formula (balanced h) h.ne

theorem Joint.error_right (j : Joint Z P Q) (h : Normalized U Z t X) :
    J₀ m (O p) * ((P*Z)ᵀ*(P*Z)) - (P*Z)ᵀ*(P*Z)*J₀ m (O p) =
      t • (J₀ m (O p) * spectral (P*U*Q)ᵀ (P*Z)ᵀ) := by
  have e : (P*Z)ᵀ = Q*Zᵀ := by rw [j.matchZ,transpose_mul,j.qs]
  have w := j.rev.error_formula (balanced h).rev h.ne
  rw [← e,transpose_transpose] at w
  rw [transpose_mul (P*U) Q,transpose_mul P U,j.ps,j.qs,← Matrix.mul_assoc Q]
  exact w

#print axioms Joint.error_left
#print axioms Joint.error_right
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
