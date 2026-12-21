module
public import SP03.CaseFlowArc

/-! Passage through a specified critical matrix with a simultaneously transverse velocity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2400000
variable {X S E : M} {d : I → ℂ}

theorem available (s : skew S) (x : Sp X) (d₀ : diagonal d = X+J*X*S)
    (e : E ∈ speeds d X) : Available X S E := by
  unfold speeds at e
  induction e using Submodule.span_induction with
  | mem a h =>
    obtain ⟨o,Q,H,T,q,b,k,t,rfl⟩ := h
    apply extract s x d₀
    cases o
    · exact actual q x b ⟨H,T,k,t,rfl⟩
    have u : Sp Xᵀ := by rw [Sp,transpose_transpose,sp_reverse x]
    have v := (actual q u b ⟨H,T,k,t,rfl⟩).tr
    simpa only [diagonal_transpose,transpose_transpose,AlgBridge.turn,ite_true] using v
  | zero => exact ⟨0,0,by simp [lie],by simp [skew],by simp [velocity]⟩
  | add a b _ _ v w =>
    obtain ⟨H,T,h,t,rfl⟩ := v
    obtain ⟨K,R,k,r,rfl⟩ := w
    refine ⟨H+K,T+R,?_,?_,?_⟩
    · rw [lie,transpose_add,Matrix.add_mul,Matrix.mul_add,add_add_add_comm,h,k,zero_add]
    · rw [skew,transpose_add,t,r,neg_add]
    · simp only [velocity,Matrix.mul_add,Matrix.add_mul]
      abel
  | smul a b _ v =>
    obtain ⟨H,T,h,t,rfl⟩ := v
    refine ⟨a • H,a • T,?_,?_,?_⟩
    · rw [lie,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,h,smul_zero]
    · rw [skew,transpose_smul,t,smul_neg]
    · simp only [velocity,Matrix.mul_smul,Matrix.smul_mul,smul_add]

def GoodVelocity {ι : Type} (d : I → ℂ) (B : ι → M) (E : M) :=
  (∀ i, pairing (B i) E ≠ 0) ∧
    ∀ p : Conic, pairing (infinity d p) E ≠ 0 ∧ test d p E ≠ 0

/-- The independent perturbation changes neither the residue nor the first derivative. -/
theorem jet_through {ι : Type} [Fintype ι] (a : AlgebraicIndependent ℚ d)
    (c : critical (diagonal d) X) (B : ι → M) (b : ∀ i, AlgBridge.Sector d (B i))
    (g : F ≃+* ℂ) :
    ∃ (E L : M) (U Y : HF), GoodVelocity d B E ∧ critical U Y ∧
      AlgebraicIndependent ℚ (flat (g.mapMatrix U)) ∧ Jet U (diagonal d) E ∧ Jet Y X L := by
  obtain ⟨E,u,o,t⟩ := transversal a c B b
  obtain ⟨x,S,⟨s,h⟩,_⟩ := normal_iff.mp c
  obtain ⟨W,Z,L,k,p,q⟩ := actual s x h (available s x h u)
  obtain ⟨U,Y,r,j,v,w⟩ := perturb g 2 k
  have i := v.add p
  have z := w.add q
  rw [sub_add_sub_cancel] at i z
  exact ⟨E,L,U,Y,⟨o,t⟩,r,j,i,z⟩

/-- Only the local escape calculation, uniform in terms of order at least two.
No selected bounded lift or numerical assumption on a diagonal quotient occurs here. -/
def LocalPoles (d : I → ℂ) :=
  ∃ (n : ℕ) (B : Fin n → M), (∀ i, AlgBridge.Sector d (B i)) ∧
    ∀ (g : F ≃+* ℂ) (E : M) (U : HF), GoodVelocity d B E →
      AlgebraicIndependent ℚ (flat (g.mapMatrix U)) → Jet U (diagonal d) E →
      416 ≤ Nat.card (Esc U)

theorem through_all (a : AlgebraicIndependent ℚ d) (h : LocalPoles d) :
    ∀ X : Fiber d, Through d X.val := by
  obtain ⟨n,B,b,s⟩ := h
  obtain ⟨g⟩ := complex_model
  intro X
  obtain ⟨E,L,U,Y,v,c,i,j,t⟩ := jet_through a X.property B b g
  exact ⟨g,U,⟨⟨Y,c⟩,t.now.1⟩,j.now,i,t.now.2,s g E U v i j⟩

end SP03.Series.DiagPhase
end
