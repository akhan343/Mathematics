module
public import SP03.AlgBridgeLines
public import SP03.RayValue

/-! At resonance a moving input hyperplane cuts the leading cone. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge


variable {m : ℕ} {p q : ℚ} {X Y : Mat m F} {d : Idx m → ℂ}

theorem vary {V : ComplexMat m} (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (T : ComplexMat m) : ∃ δ : Derivation ℚ ℂ ℂ, (∀ i, δ (d i)=0) ∧ md δ V=T := by
  obtain ⟨δ,t⟩ := independent_free h (Sum.elim (fun _ => 0) (flat T))
  exact ⟨δ,fun i => t (.inl i),Matrix.ext fun i j => t (.inr (i,j))⟩

def input (d : Idx m → ℂ) (Y : Mat m F) := datum (diagonal d) + Y

theorem first_value (c : critical (input d Y) X) (b : low p Y) (u : 0<p)
    (l : low q X) (z : q<0) (a : ℂ) (δ : Derivation ℚ ℂ ℂ) (r : ∀ i, δ (d i)=0) :
    a * ((q+p:ℚ):ℂ) * (value (input d Y) X).coeff (q+p) +
      δ ((value (input d Y) X).coeff (q+p)) =
      -2 * pairing (part q X) (part p (md (differentiate a δ) Y)) := by
  have j : md (differentiate a δ) (input d Y)=md (differentiate a δ) Y := by
    ext i k : 1
    change differentiate a δ (HahnSeries.C (diagonal d i k) + Y i k)=_
    rw [map_add,diff_C,show δ (diagonal d i k)=0 by by_cases h : i=k <;> simp [h,r],
      map_zero,zero_add]; rfl
  have w : low 0 (input d Y) := (datum_low _).add (b.mono u.le)
  have y := congrArg (fun x : F => x.coeff (q+p)) (Ray.series_envelope c (differentiate a δ))
  have k := Ray.first_pair ((w.mono z.le).sub l) (low_diff a δ b)
  rw [part_sub,low_iff.mp w _ z,zero_sub] at k
  rw [j] at y
  simp only [coeff_diff,two_mul,HahnSeries.coeff_add,k] at y
  simp only [pairing,transpose_neg,Matrix.neg_mul,trace_neg] at y ⊢
  linear_combination y

theorem euler (c : critical (input d Y) X) (b : low p Y) (u : 0<p)
    (l : low q X) (z : q<0) :
    ((q+p:ℚ):ℂ) * (value (input d Y) X).coeff (q+p) =
      -2 * p * pairing (part q X) (part p Y) := by
  have k := first_value c b u l z 1 0 (fun _ => rfl)
  rw [euler_part,one_mul,zero_apply,add_zero,pairing,Matrix.mul_smul,
    trace_smul,smul_eq_mul,← mul_assoc] at k
  exact k

theorem recover_entry (c : critical (input d Y) X) (b : low p Y) (u : 0<p)
    (l : low q X) (z : q<0) (δ : Derivation ℚ ℂ ℂ) (r : ∀ i, δ (d i)=0)
    {i k : Idx m} (j : md δ (part p Y)=Matrix.single i k 1) :
    δ ((value (input d Y) X).coeff (q+p)) = -2 * part q X i k := by
  have w := first_value c b u l z 0 δ r
  rwa [zero_mul,zero_mul,zero_add,Ray.first_diff,j,pairing,trace_mul_comm,
    trace_single_mul,one_smul,transpose_apply] at w

theorem value_nonzero (c : critical (input d Y) X) (b : low p Y) (u : 0<p)
    (l : low q X) (z : q<0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) (w : part q X ≠ 0) :
    (value (input d Y) X).coeff (q+p) ≠ 0 := by
  intro t
  apply w
  ext i j
  obtain ⟨δ,r,k⟩ := vary h (Matrix.single i j 1)
  have v := recover_entry c b u l z δ r k
  rw [t,map_zero] at v
  exact (mul_eq_zero.mp v.symm).resolve_left (by norm_num)

theorem resonance (c : critical (input d Y) X) (b : low p Y) (u : 0<p)
    (l : low q X) (z : q<0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) (w : part q X ≠ 0) :
    pairing (part q X) (part p Y) = 0 ↔ q = -p := by
  have r := euler c b u l z
  have t : (-2:ℂ) * p ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast u.ne')
  constructor
  · intro j
    rw [j,mul_zero] at r
    have k := (mul_eq_zero.mp r).resolve_right (value_nonzero c b u l z h w)
    exact eq_neg_of_add_eq_zero_left (by exact_mod_cast k)
  intro j
  rw [j]
  rw [j,neg_add_cancel,Rat.cast_zero,zero_mul] at r
  exact (mul_eq_zero.mp r.symm).resolve_left t

theorem value_separates {Z : Mat m F} (c : critical (input d Y) X)
    (c' : critical (input d Y) Z) (b : low p Y) (u : 0<p)
    (l : low q X) (l' : low q Z) (z : q<0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (t : (value (input d Y) X).coeff (q+p)=(value (input d Y) Z).coeff (q+p)) :
    part q X = part q Z := by
  ext i j
  obtain ⟨δ,r,k⟩ := vary h (Matrix.single i j 1)
  apply mul_left_cancel₀ (by norm_num : (-2:ℂ)≠0)
  rw [← recover_entry c b u l z δ r k,← recover_entry c' b u l' z δ r k,t]

end SP03.Series.BoundaryRoute
end
