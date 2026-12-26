module
public import SP03.SymSpectrumProject

/-! The moment law follows for normalized poles of every possible rank
in dimension eight from the corresponding half-rank summand identities. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix Module PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {m p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] {Y W D : Mat m K}

def Mixed (D W : Mat m K) : Prop :=
  (W*Dᵀ).trace = 0 ∧
  ∀ n : ℕ, (J₀ m K * W * J₀ m K * Dᵀ * (W*Dᵀ)^(2*n+1)).trace = 0

theorem Mixed.moments (h : Mixed D W) : Moments D W := by
  refine ⟨h.1,Or.inr ⟨?_,h.2 1⟩⟩
  simpa only [Nat.mul_zero,Nat.zero_add,pow_one] using h.2 0

theorem Remains.moments (r : Remains D Y W) (h : Mixed D W) : Moments D Y := by
  obtain ⟨R,rfl,a,b,c,l,s⟩ := r
  have z : (R*Dᵀ).trace = 0 := by
    have e : IsNilpotent (R*Dᵀ) :=
      ⟨2,by rw [pow_two,← Matrix.mul_assoc,c,Matrix.zero_mul]⟩
    exact (isNilpotent_trace_of_isNilpotent e).eq_zero
  obtain ⟨q₁,q₃⟩ := SymTraceResidual.delete a b c l s
  unfold SymTraceResidual.moment at q₁ q₃
  rw [pow_one,pow_one] at q₁
  refine ⟨by rw [Matrix.add_mul,trace_add,h.1,z,add_zero],Or.inr ⟨?_,?_⟩⟩
  · exact q₁.trans (by simpa only [Nat.mul_zero,Nat.zero_add,pow_one] using h.2 0)
  exact q₃.trans (h.2 1)

variable {U Z P Q : Mat m (O p)} {t : O p} {V : Mat m ℂ_[p]}

theorem Joint.adapt (j : Joint Z P Q) (h : Normalized U Z t V)
    (e : Part (spectral ((red p).mapMatrix U) ((red p).mapMatrix Z)) ((red p).mapMatrix P))
    (f : Part (spectral ((red p).mapMatrix U)ᵀ ((red p).mapMatrix Z)ᵀ) ((red p).mapMatrix Q)) :
    Adapt.Half (P*Z) P Q := by
  have a := j.map (red p)
  obtain ⟨b,c⟩ := leading_both h
  constructor
  · rw [map_mul]
    exact a.half b e.comm e.unit
  · rw [map_mul,← rank_transpose ((red p).mapMatrix P * _),a.tr]
    exact a.rev.half c f.comm f.unit

theorem Joint.whole (z : ((red p).mapMatrix Z).rank = m) :
    Adapt.Half ((1 : Mat m (O p))*Z) 1 1 := by
  constructor <;> rw [Matrix.one_mul,map_one,rank_one,z] <;> simp [Idx,two_mul]

theorem reduced_anti_rev (h : Normalized U Z t V) :
    spectral ((red p).mapMatrix U)ᵀ ((red p).mapMatrix Z)ᵀ * J₀ m (k p) =
      -(J₀ m (k p) * spectral ((red p).mapMatrix U)ᵀ ((red p).mapMatrix Z)ᵀ) := by
  have e := congrArg (red p).mapMatrix ((balanced h).rev.anti h.ne)
  rwa [map_mul,map_neg,map_mul,spectral_map,map_tr,map_tr,map_j] at e

/-- The remaining geometric input concerns a single half-rank block.
The ambient matrices in the moments are the unprojected datum and the
projected leading matrix. -/
def HalfLaw (m p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {U Z P Q : Mat m (O p)} {t : O p} {V : Mat m ℂ_[p]},
    Joint Z P Q → Normalized U Z t V → Adapt.Half (P*Z) P Q →
    Mixed ((red p).mapMatrix U) ((red p).mapMatrix (P*Z))

theorem normalize_moments (two : (2:k p) ≠ 0) (block : HalfLaw m p) (dim : m ≤ 4)
    (h : Normalized U Z t V) :
    Moments ((red p).mapMatrix U) ((red p).mapMatrix Z) := by
  obtain ⟨s,v⟩ := leading_both h
  have b := rank_bound s
  by_cases w : ((red p).mapMatrix Z).rank = m
  · have l := block (Joint.full Z) h (Joint.whole w)
    rw [Matrix.one_mul] at l
    exact l.moments
  obtain ⟨P,Q,j,e,f⟩ := normalized_projectors h
  have l := block j h (j.adapt h e f)
  rw [map_mul] at l
  have r := residual (isUnit_iff_ne_zero.mpr two) (j.map (red p)) s v (residual_cubic h)
      (by omega) e f (reduced_anti h) (reduced_anti_rev h) l.1
  rcases r with nil|rest
  · exact (TraceUnit.of_nil (red p) nil).moments two
  exact rest.moments l

theorem of_half (two : (2:k p) ≠ 0) (block : HalfLaw 4 p) (D : Mat 4 (k p)) :
    Law D := by
  intro U Z t V d h
  rw [← d]
  exact normalize_moments two block le_rfl h

#print axioms Joint.adapt
#print axioms normalize_moments
#print axioms of_half
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
