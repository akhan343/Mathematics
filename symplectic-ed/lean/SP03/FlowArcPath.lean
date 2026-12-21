module
public import SP03.FlowArcLoop

/-! Polynomial interpolation in the critical incidence with a chosen initial velocity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.PolynomialArc
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2500000

variable {X W V E S T K : M} {d : I → ℂ}

theorem multiplier (s : skew S) (t : skew T) (k : skew K) :
    ∃ R : HF, skew R ∧ Jet R S T ∧ Ends 2 R K := by
  let L := K-(S+T)
  have u : skew L := by
    rw [skew,show L = K-(S+T) from rfl,transpose_sub,transpose_add,k,s,t]
    abel
  have n : datum (-L) = -datum L := map_neg (HahnSeries.C : ℂ →+* F).mapMatrix _
  have q {A : Type} [Field A] (a : A) (B : Mat 4 A) : a • (-B) = -(a • B) := smul_neg _ _
  refine ⟨datum S + mono 1 T + parameter^2 • datum L,?_,?_,?_⟩
  · rw [skew,transpose_add,skew_linear s t,transpose_smul,
      show (datum L)ᵀ=datum Lᵀ from rfl,u,n,q]
    abel
  · simpa only [add_zero] using (Jet.linear S T).add (sqstep L)
  · rw [step_eq]
    simpa only [L,add_sub_cancel] using
      (((Ends.constant S).widen (by decide)).add (Ends.first T)).add (Ends.second L)

/-- Both points may be singular in their respective critical fibres. -/
theorem interpolate (c : critical (diagonal d) X) (w : critical V W)
    (e : E ∈ speeds d X) :
    ∃ (U Y : HF) (L : M), critical U Y ∧ Jet U (diagonal d) E ∧ Jet Y X L ∧
      Ends 66 U V ∧ Ends 64 Y W := by
  obtain ⟨x,S,⟨s,b⟩,_⟩ := normal_iff.mp c
  obtain ⟨v,K,⟨k,a⟩,_⟩ := normal_iff.mp w
  obtain ⟨H,T,h,t,rfl⟩ := available s x b e
  obtain ⟨P,p,j,z⟩ := transit x v
  obtain ⟨Q,q,m,o⟩ := loop h
  obtain ⟨R,r,l,i⟩ := multiplier s t k
  let Y := P*Q
  have y : Sp Y := product_sp p q
  have f : Jet Y X (X*H) := by
    simpa only [Matrix.mul_one,Matrix.zero_mul,zero_add] using j.mul m
  have g : Ends 64 Y W := by simpa only [Matrix.mul_one] using z.mul o
  refine ⟨Y+std 4 F*Y*R,Y,X*H,?_,?_,f,?_,g⟩
  · refine polynomial_system.mpr ⟨y,?_⟩
    rw [multiplier_extract y rfl r]
    simp [skew,show Rᵀ= -R from r]
  · rw [b]
    simpa only [velocity,Matrix.zero_mul,zero_add,add_assoc] using
      f.add ((Jet.standard.mul f).mul l)
  rw [a]
  exact (g.widen (by decide)).add ((Ends.std.mul g).mul i)

theorem independent_target :
    ∃ V W : M, AlgebraicIndependent ℚ (flat V) ∧ critical V W := by
  obtain ⟨V,a,_⟩ := witnesses 4
  obtain ⟨e⟩ := independent_count a
  let W := e.symm ⟨0,(degree_bounds 4).1⟩
  exact ⟨V,W.val,a,W.property⟩

theorem transverse {ι : Type} [Fintype ι] (a : AlgebraicIndependent ℚ d)
    (c : critical (diagonal d) X) (B : ι → M) (b : ∀ i, AlgBridge.Sector d (B i))
    (w : critical V W) :
    ∃ (E L : M) (U Y : HF), GoodVelocity d B E ∧ critical U Y ∧ Jet U (diagonal d) E ∧
      Jet Y X L ∧ Ends 66 U V ∧ Ends 64 Y W := by
  obtain ⟨E,u,o,t⟩ := transversal a c B b
  obtain ⟨U,Y,L,k,p,q,r,s⟩ := interpolate c w u
  exact ⟨E,L,U,Y,⟨o,t⟩,k,p,q,r,s⟩

end SP03.Series.DiagPhase.PolynomialArc
end
