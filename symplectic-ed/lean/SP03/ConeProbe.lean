module
public import SP03.ConeDrive
public import SP03.ConeCutoff

/-! A single scalar functional detects the orders of countably many matrices.
The chosen derivation is Euler on the second perturbation and fixes the functional. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase DiagonalLoss
set_option maxHeartbeats 3000000

variable {d : Idx 4 → ℂ} {X E V L : M} {U Z : HF} {r t q : ℚ} {δ : Derv}

open HahnSeries

def Sees (L : M) (Z : HF) := ∀ q, part q Z ≠ 0 →
  pairing (part q Z) L ≠ 0 ∧ pairing (part q Z) L ≠ -1

theorem Still.sub {θ : Derv} (k : Still d X E U δ) (w : Still d X E U θ) :
    Still d X E U (δ-θ) := by
  have s (W : M) : md (δ-θ) W=md δ W - md θ W := by ext; rfl
  refine ⟨fun i => sub_eq_zero.mpr ((k.1 i).trans (w.1 i).symm),?_,?_,?_⟩
  · rw [s,k.2.1,w.2.1,sub_self]
  · rw [s,k.2.2.1,w.2.2.1,sub_self]
  have g : md (differentiate 0 (δ-θ)) U =
      md (differentiate 0 δ) U - md (differentiate 0 θ) U := by
    ext i j q
    change (differentiate 0 (δ-θ) (U i j)).coeff q =
      (differentiate 0 δ (U i j) - differentiate 0 θ (U i j)).coeff q
    simp [coeff_diff]
  rw [g,k.2.2.2,w.2.2.2,sub_self]

theorem probe {α : Type} [Countable α] (h : Ready d X E U V) (Z : α → HF) :
    ∃ L : M, ∃ δ : Derv, Still d X E U δ ∧ md δ V=V ∧ md δ L=0 ∧
      ∀ j, Sees L (Z j) := by
  let f : I ⊕ Entry 4 ⊕ Entry 4 ⊕ (ℚ × Entry 4) ⊕ Entry 4 ⊕ α × ℚ × Entry 4 → ℂ :=
    Sum.elim d (Sum.elim (flat X) (Sum.elim (flat E) (Sum.elim (fun i => flat (part i.1 U) i.2)
      (Sum.elim (flat V) fun i => flat (part i.2.1 (Z i.1)) i.2.2))))
  obtain ⟨w,_,a⟩ := supplies (ι:=Entry 4) f
  let L := matrixOf w
  obtain ⟨η,b,y⟩ := h V
  obtain ⟨θ,g,l⟩ := a (flat (md η L))
  have u : Still d X E U θ := by
    refine ⟨fun i => g (.inl i), Matrix.ext fun i j => g (.inr (.inl (i,j))),
      Matrix.ext fun i j => g (.inr (.inr (.inl (i,j)))),?_⟩
    ext i j q
    change (differentiate 0 θ (U i j)).coeff q = 0
    simpa only [coeff_diff,zero_mul,mul_zero,zero_add,add_zero] using
      (show θ ((U i j).coeff q)=0 from g (.inr (.inr (.inr (.inl (q,i,j))))))
  have v : md θ V=0 :=
    Matrix.ext fun i j => g (.inr (.inr (.inr (.inr (.inl (i,j))))))
  have s (W : M) : md (η-θ) W=md η W - md θ W := by ext; rfl
  refine ⟨L,η-θ,b.sub u,by rw [s,y,v,sub_zero],?_,?_⟩
  · have i : md θ L=md η L := Matrix.ext fun j k => l (j,k)
    rw [s,i,sub_self]
  intro j q n
  have test (c : ℂ) (fix : ∀ D : Derv, D c = 0) : pairing (part q (Z j)) L≠c := by
    intro r
    apply n
    ext x z
    obtain ⟨D,d₀,k⟩ := a (flat (Matrix.single x z 1))
    have o : md D (part q (Z j))=0 :=
      Matrix.ext fun i m => d₀ (.inr (.inr (.inr (.inr (.inr (j,q,i,m))))))
    have p : md D L=Matrix.single x z 1 := Matrix.ext fun i m => k (i,m)
    have e := congrArg D r
    rw [md_pairing,o,p,fix,pairing,transpose_zero,Matrix.zero_mul,trace_zero,zero_add,
      pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at e
    exact e
  exact ⟨test _ (by simp),test _ (by simp)⟩

#print axioms probe

end SP03.Series.PoleVariation
end
