module
public import SP03.FlowPoleTwist

/-! Counting poles on both twist-fixed inputs and general Hahn jets. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss Function
set_option maxHeartbeats 2400000
variable {U : HF} {d : I → ℂ} {E : M} {g : F ≃+* ℂ}

/-- Separating leading coefficients works even when each phase is obtained
from a different starting input. -/
theorem phase_count (h : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) (L : Slot → M)
    (z : ∀ i, L i ≠ 0)
    (sep : ∀ i j, rate i=rate j → AlgBridge.line (L i) = AlgBridge.line (L j) → i=j)
    (sol : ∀ (i : Slot) (j : Fin (width i)), ∃ Y : HF, critical U Y ∧ low (rate i) Y ∧
      part (rate i) Y = phase ((j.val : ℚ)*rate i) • L i) :
    416 ≤ Nat.card (Esc U) := by
  choose Y c l e using sol
  have nz (i : Slot) (j : Fin (width i)) : phase ((j.val:ℚ)*rate i) ≠ 0 :=
    Complex.exp_ne_zero _
  have lead_ne (i : Slot) (j : Fin (width i)) : part (rate i) (Y i j) ≠ 0 :=
    by rw [e]; exact smul_ne_zero (nz i j) (z i)
  have line (i : Slot) (j : Fin (width i)) :
      AlgBridge.line (part (rate i) (Y i j)) = AlgBridge.line (L i) := by
    rw [e]
    exact Eq.symm (Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ (nz i j),rfl⟩)
  let y (b : Branch) : Esc U := ⟨⟨Y b.1 b.2,c b.1 b.2⟩,
    fun m => lead_ne b.1 b.2 (low_iff.mp m _ (rates _).1)⟩
  have le (i u : Slot) (j : Fin (width i)) (k : Fin (width u)) (t : Y i j = Y u k) :
      rate u ≤ rate i := by
    by_contra! m
    exact lead_ne i j ((congrArg (part (rate i)) t).trans (low_iff.mp (l u k) _ m))
  have inj : Injective y := by
    rintro ⟨i,j⟩ ⟨r,k⟩ w
    have v : Y i j = Y r k := congrArg (fun x => x.val.val) w
    have eq := le_antisymm (le r i k j v.symm) (le i r j k v)
    have ir := sep i r eq (by rw [← line i j,← line r k,v,eq])
    subst r
    have t := congrArg (part (rate i)) v
    rw [e,e] at t
    have jk : j=k := (rates i).2 ((smul_left_injective ℂ (z i)) t)
    rw [jk]
  obtain ⟨b⟩ := independent_equiv h
  let := Finite.of_equiv _ b.symm
  rw [← branch_card]
  exact Nat.card_le_card_of_injective y inj

/-- One seed per line at any fixed input. -/
def FixedSeeds (d : I → ℂ) (U : HF) :=
  ∃ X : Slot → HF, (∀ i, critical U (X i)) ∧
    (∀ i, low (rate i) (X i)) ∧ (∀ i, part (rate i) (X i) ≠ 0) ∧
    (∀ i, initial X (.inl i) = AlgBridge.line (lead d i)) ∧
    Injective (fun j => initial X (.inr j))

theorem fixed_count (a : AlgebraicIndependent ℚ d)
    (h : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) (r : rot U = U)
    (w : FixedSeeds d U) : 416 ≤ Nat.card (Esc U) := by
  obtain ⟨X,c,l,z,y,t⟩ := w
  refine phase_count h (fun i => part (rate i) (X i)) z ?_ ?_
  · intro i j p k
    change initial X i = initial X j at k
    have ne (i : Index) (j : Fin 16) : rate (.inl i) ≠ rate (.inr j) := by
      rcases i with ⟨_,_,_,x|⟨b|b,h⟩⟩ <;> norm_num [rate,rateL]
    rcases i with i|i <;> rcases j with j|j
    · rw [y,y] at k
      exact congrArg Sum.inl (separate a k)
    · exact (ne i j p).elim
    · exact (ne j i p.symm).elim
    exact congrArg Sum.inr (t k)
  intro i j
  refine ⟨rot^[j.val] (X i),?_,low_iff.mpr (fun q b => ?_),iter _ _ _⟩
  · have k := turn_solution (c i) j.val
    rw [Function.iterate_fixed r] at k
    exact k
  rw [iter,low_iff.mp (l i) q b,smul_zero]

theorem Family.count (f : Family d E) (a : AlgebraicIndependent ℚ d)
    (h : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) (v : Jet U (diagonal d) E) :
    416 ≤ Nat.card (Esc U) :=
  phase_count h f.L f.nonzero (f.lines a) fun i j => seed_twist v (f.seed i) j.val

/-- A sufficient certificate using only complex and polynomial data. -/
def Uniform (d : I → ℂ) :=
  ∃ (n : ℕ) (B : Fin n → M), (∀ i, AlgBridge.Sector d (B i)) ∧
    ∀ E : M, GoodVelocity d B E → Nonempty (Family d E)

theorem local_of_charts (a : AlgebraicIndependent ℚ d) (u : Uniform d) :
    LocalPoles d := by
  obtain ⟨n,B,b,f⟩ := u
  refine ⟨n,B,b,fun g E U v h j => ?_⟩
  obtain ⟨w⟩ := f E v
  exact w.count a h j

end SP03.Series.DiagPhase.FlowPole
end
