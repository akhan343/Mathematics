module
public import SP03.DiagPhaseTwist

/-! An explicit list of sufficient Puiseux witnesses. Existence of the witnesses is a separate obligation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

open DiagonalLoss Triple.Census Triple.FourSplit

def widthL : Label → ℕ
  | .inl _ => 3
  | .inr (.inl _,_) => 2
  | .inr (.inr _,_) => 4

def rateL : Label → ℚ
  | .inl _ => -1/3
  | .inr (.inl _,_) => -1/2
  | .inr (.inr _,_) => -3/4

abbrev Slot := Index ⊕ Fin 16
def width : Slot → ℕ := Sum.elim (fun i => widthL i.2.2.2) (fun _ => 1)
def rate : Slot → ℚ := Sum.elim (fun i => rateL i.2.2.2) (fun _ => -1)

theorem total : (∑ i, width i) = 416 := by
  simp [width,Index,Label,Fintype.sum_sum_type,Fintype.sum_prod_type,widthL]

theorem rates (i : Slot) : rate i < 0 ∧ spaced (width i) (rate i) := by
  rcases i with ⟨a,b,c,x|⟨y|y,z⟩⟩|i
  · exact ⟨by norm_num [rate,rateL],by simpa [rate,rateL,width,widthL] using
      (reciprocal (le_refl 3))⟩
  · exact ⟨by norm_num [rate,rateL],by simpa [rate,rateL,width,widthL] using
      (reciprocal (le_refl 2))⟩
  · exact ⟨by norm_num [rate,rateL],quarters⟩
  exact ⟨by norm_num [rate],by simpa [width,rate] using (reciprocal (le_refl 1))⟩

variable {d : I → ℂ} {V : ComplexMat 4}

def initial (X : Slot → Mat 4 F) (j : Slot) := AlgBridge.line (part (rate j) (X j))

/-- One critical matrix for each direction on the same ray. -/
def Witnesses (d : I → ℂ) (V : ComplexMat 4) :=
  ∃ X : Slot → Mat 4 F, (∀ i, critical (ray d V) (X i)) ∧
    (∀ i, low (rate i) (X i)) ∧ (∀ i, part (rate i) (X i) ≠ 0) ∧
    (∀ i, initial X (.inl i) = AlgBridge.line (lead d i)) ∧
    Function.Injective (fun j => initial X (.inr j))

theorem poles (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (w : Witnesses d V) :
    416 ≤ Nat.card (Esc (ray d V)) := by
  obtain ⟨X,c,l,z,y,t⟩ := w
  rw [← total]
  apply many a width rate (fun i => (rates i).1) (fun i => (rates i).2) X c l z
  have ne (i : Index) (j : Fin 16) : rate (.inl i) ≠ rate (.inr j) := by
    rcases i with ⟨_,_,_,x|⟨b|b,h⟩⟩ <;> norm_num [rate,rateL]
  intro i j p k
  change initial X i = initial X j at k
  rcases i with i|i <;> rcases j with j|j
  · rw [y,y] at k
    exact congrArg Sum.inl (separate (a.comp Sum.inl Sum.inl_injective) k)
  · exact (ne i j p).elim
  · exact (ne j i p.symm).elim
  exact congrArg Sum.inr (t k)

theorem gap (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (w : Witnesses d V) :
    Nat.card (Reg d) + 416 ≤ edDegree 4 := by
  obtain ⟨g⟩ := complex_model
  have u := independent_input g (mono_low 1 V) (by rw [part_mono]; exact a)
  exact (Nat.add_le_add_left (poles a w) _).trans
    (regular_add_poles (input_reduction d (mono_low 1 V) one_pos) u).2

theorem penalty (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (w : Witnesses d V)
    (f : Finite (Fiber d)) : 416 ≤ loss d := by
  rw [count_four d f (mono_low 1 V) one_pos (by rw [part_mono]; exact a)]
  exact poles a w

end SP03.Series.DiagPhase
end
