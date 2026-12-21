module
public import SP03.DiagPhaseDecision

/-! Exact parametrization of the escaping solutions if the lower bound is attained. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Function Matrix Gauge.Plane.Pole AlgBridge
open DiagonalLoss Triple.Census Triple.FourSplit Module
set_option maxHeartbeats 2800000
variable {d : I → ℂ} {V : ComplexMat 4}

abbrev Branch := Σ i : Slot, Fin (width i)

theorem branch_card : Nat.card Branch = 416 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simpa using total

theorem branch_rates :
    (∑ i : Slot, if rate i = -1 then width i else 0) = 16 ∧
    (∑ i : Slot, if rate i = -1/3 then width i else 0) = 144 ∧
    (∑ i : Slot, if rate i = -1/2 then width i else 0) = 128 ∧
    (∑ i : Slot, if rate i = -3/4 then width i else 0) = 128 := by
  norm_num [width,rate,Index,Label,Fintype.sum_sum_type,Fintype.sum_prod_type,widthL,rateL]

theorem gap_bijection {α β : Type} [Finite α] [Finite β] (y : α → β)
    (inj : Injective y) (c : Nat.card α = Nat.card β) :
    ∃ e : α ≃ β, ∀ i, e i = y i := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
  exact ⟨Equiv.ofBijective y ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,c⟩),
    fun _ => rfl⟩

/-- A labelled parametrization with the specified leading orders, lines and inertia action. -/
def Exhaustive (d : I → ℂ) (V : ComplexMat 4) :=
  ∃ (X : Slot → Mat 4 F) (e : Branch ≃ Esc (ray d V)),
    (∀ i, initial X (.inl i) = AlgBridge.line (lead d i)) ∧
    Injective (fun j => initial X (.inr j)) ∧
    ∀ i j, let Y := (e ⟨i,j⟩).val.val
           Y = rot^[j.val] (X i) ∧ low (rate i) Y ∧ part (rate i) Y ≠ 0 ∧
           AlgBridge.line (part (rate i) Y) = initial X i

theorem exhaustive (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (w : Witnesses d V)
    (h : Nat.card (Esc (ray d V)) = 416) : Exhaustive d V := by
  obtain ⟨X,c,l,z,y,t⟩ := w
  have sep (i j : Slot) (p : rate i = rate j) (k : initial X i = initial X j) : i=j := by
    have ne (i : Index) (j : Fin 16) : rate (.inl i) ≠ rate (.inr j) := by
      rcases i with ⟨_,_,_,x|⟨b|b,h⟩⟩ <;> norm_num [rate,rateL]
    rcases i with i|i <;> rcases j with j|j
    · rw [y,y] at k
      exact congrArg Sum.inl (separate (a.comp Sum.inl Sum.inl_injective) k)
    · exact (ne i j p).elim
    · exact (ne j i p.symm).elim
    exact congrArg Sum.inr (t k)
  obtain ⟨b,inj,v⟩ := spin_injection width rate (fun i => (rates i).1)
    (fun i => (rates i).2) X c l z sep
  have : Finite (Esc (ray d V)) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨e,r⟩ := gap_bijection b inj (branch_card.trans h.symm)
  refine ⟨X,e,y,t,fun i j => ?_⟩
  dsimp only
  rw [r,v]
  refine ⟨rfl,low_iff.mpr (fun q hq => ?_),?_⟩
  · rw [iter,low_iff.mp (l i) q hq,smul_zero]
  rw [iter]
  have u : phase ((j.val : ℚ)*rate i) ≠ 0 := Complex.exp_ne_zero _
  exact ⟨smul_ne_zero u (z i),
    Eq.symm (Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ u,rfl⟩)⟩

theorem regular_through (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (w : Witnesses d V) (X : Reg d) : Through d X.val := by
  obtain ⟨g⟩ := complex_model
  have u := independent_input g (mono_low 1 V) (by rw [part_mono]; exact a)
  have h := input_reduction d (mono_low 1 V) one_pos
  obtain ⟨Y,v⟩ := lift_regular h X
  exact ⟨g,_,Y,h,u,v,poles a w⟩

/-- When the budget is exhausted, reduction is a bijection even without
a hypothesis excluding other points on the *special* fiber. -/
theorem split_ray (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (p : Packets d)
    (w : Witnesses d V) (g : GenericCount 4 31392) :
    Exhaustive d V ∧ ∃ e : Reg d ≃ Bdd (ray d V), ∀ X, part 0 (e X).val.val = X.val := by
  classical
  obtain ⟨r,h,_⟩ := (lower a p w).2 g
  refine ⟨exhaustive a w h,?_⟩
  obtain ⟨j⟩ := complex_model
  have u := independent_input j (mono_low 1 V) (by rw [part_mono]; exact a)
  obtain ⟨e⟩ := independent_equiv u
  let := Finite.of_equiv _ e.symm
  have k := Nat.card_congr ((Equiv.sumCompl (fun Z : DiagonalLoss.Solutions (ray d V) => low 0 Z.val)).trans e)
  rw [Nat.card_sum,Nat.card_fin] at k
  have c : Nat.card (Reg d) = Nat.card (Bdd (ray d V)) := by
    rw [generic_iff_degree] at g
    change Nat.card (Bdd (ray d V)) + Nat.card (Esc (ray d V)) = edDegree 4 at k
    omega
  choose Y y using lift_regular (input_reduction d (mono_low 1 V) one_pos)
  have i : Injective Y := by
    intro X Z t
    apply Subtype.ext
    rw [← y,← y,t]
  have := Finite.of_injective Y i
  obtain ⟨b,s⟩ := gap_bijection Y i c
  exact ⟨b,fun X => (congrArg (fun A : Bdd (ray d V) => part 0 A.val.val)
    (s X)).trans (y X)⟩

end SP03.Series.DiagPhase
end
