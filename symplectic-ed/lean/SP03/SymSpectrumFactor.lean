module
public import SP03.SymSpectrumResidual

/-! Exact spectral projectors over the valuation ring by polynomial
factorization. The field is algebraically closed and the valuation
ring is integrally closed, so every monic polynomial splits already
over the valuation ring. No Hensel iteration is required. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix Polynomial PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {p : ℕ} [Fact p.Prime]

theorem has_factor {g : (O p)[X]} (h : g.Monic) (n : g.natDegree ≠ 0) :
    ∃ (a : O p) (q : (O p)[X]), g = (X-C a)*q ∧ q.Monic ∧ q.natDegree < g.natDegree := by
  let a := algebraMap (O p) ℂ_[p]
  have d : (g.map a).degree ≠ 0 := by
    rw [degree_eq_natDegree (h.map a).ne_zero,h.natDegree_map a]
    exact_mod_cast n
  obtain ⟨x,e⟩ := IsAlgClosed.exists_root _ d
  have i : IsIntegral (O p) x := by
    refine ⟨g,h,?_⟩
    rw [eval₂_eq_eval_map]
    exact e
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp i
  have k : X - C y ∣ g := by
    apply dvd_iff_isRoot.mpr
    apply (map_eq_zero_iff a (IsFractionRing.injective (O p) ℂ_[p])).mp
    rw [← eval₂_at_apply,eval₂_eq_eval_map]
    exact e
  obtain ⟨q,rfl⟩ := k
  have u := (monic_X_sub_C y).of_mul_monic_left h
  refine ⟨y,q,rfl,u,?_⟩
  rw [natDegree_mul (monic_X_sub_C y).ne_zero u.ne_zero,natDegree_X_sub_C]
  omega

theorem separate {a b : O p} (l : red p a = 0) (r : red p b ≠ 0) :
    IsCoprime (X-C a) (X-C b) := by
  apply isCoprime_X_sub_C_of_isUnit_sub
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  change red p (a-b) ≠ 0
  rw [map_sub,l,zero_sub,neg_ne_zero]
  exact r

theorem factors {g : (O p)[X]} (h : g.Monic) :
    ∃ (s u : (O p)[X]) (n : ℕ), g = s*u ∧ s.map (red p) = X^n ∧ IsCoprime s u ∧
      (∀ a, red p a = 0 → IsCoprime (X-C a) u) ∧
      (∀ b, red p b ≠ 0 → IsCoprime s (X-C b)) := by
  by_cases z : g.natDegree = 0
  · refine ⟨1,1,0,by rw [eq_one_of_monic_natDegree_zero h z,one_mul],by simp,
      ⟨1,0,by simp⟩,fun a _ => ⟨0,1,by simp⟩,fun b _ => ⟨1,0,by simp⟩⟩
  obtain ⟨a,q,e,w,t⟩ := has_factor h z
  obtain ⟨s,u,n,f,m,c,l,r⟩ := factors w
  by_cases b : red p a = 0
  · refine ⟨(X-C a)*s,u,n+1,?_,?_,(l a b).mul_left c,l,
      fun x hx => (separate b hx).mul_left (r x hx)⟩
    · rw [e,f,mul_assoc]
    · rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,b,
        map_zero,sub_zero,m,pow_succ']
  refine ⟨s,(X-C a)*u,n,?_,m,(r a b).mul_right c,fun x hx => (separate hx b).mul_right (l x hx),r⟩
  rw [e,f,mul_left_comm]
termination_by g.natDegree

/-- A common polynomial selector. The companion polynomial acts as
the inverse of the variable on the selected summand. -/
theorem selector {g : (O p)[X]} (h : g.Monic) :
    ∃ (f a s : (O p)[X]) (n : ℕ), s.map (red p) = X^n ∧
      g ∣ f*f-f ∧ g ∣ a*X*f-f ∧ g ∣ s*(1-f) := by
  obtain ⟨s,u,n,e,m,⟨v,w,t⟩,l,_⟩ := factors h
  have cop : IsCoprime X u := by simpa using l 0 (map_zero _)
  obtain ⟨a,b,r⟩ := cop
  refine ⟨v*s,a,s,n,m,?_,?_,?_⟩
  · refine ⟨-(v*w),?_⟩
    rw [e]
    linear_combination v*s*t
  · refine ⟨-(b*v),?_⟩
    rw [e]
    linear_combination v*s*r
  · refine ⟨w,?_⟩
    rw [e]
    linear_combination -s*t

#print axioms selector
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
