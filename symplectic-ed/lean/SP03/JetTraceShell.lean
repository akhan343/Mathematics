module
public import SP03.JetTraceBefore

/-! Free fourth-order motion of the normalized cubic pole, uniform in the rate derivative. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

theorem trace_shell {P V W A : M ℂ} {q : B ℂ} {L R D : ComplexMat 4} {r : ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P)
    (s : Shape P) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace=0)
    (ht' : (spinDir P q 1 1).trace≠0) (h : tLeft P P=0)
    (h' : tLeft P (spinDir P q) + tLeft (spinDir P q) P=0)
    (g : FreeBlocks (spinDir P q)) (b : FreeBlocks V) (w : FreeBlocks W)
    (a : FreeBlocks A) (z : r≠0) :
    ∃ (H₂ : B ℂ) (J : M ℂ), J 3 0 = 0 ∧ ∀ (μ : ℂ) (Y : M ℂ), FreeBlocks Y →
      ∃ U : Mat 4 F, Before L R U r H₂ ∧ low 5 (U-(datum D +
      mono 1 (data L R (spinDir P q)) +
      mono 2 (data L R (V+r • traceL P q)) +
      mono 3 (data L R (W+μ • A+r • traceK P q V+μ • traceL P q)) +
      mono 4 (data L R (Y+J+μ • (traceK P q V+r • traceN P q A))))) := by
  let T := spinDir P q
  let N := tRem P (tS P) (tZ P T) (tA P T V) 0 1 1
  refine ⟨r • tCorner P (tS P) (tZ P T) (tA P T V) 0,
    r • traceX P q V W + r^2 • N,?_,?_⟩
  · simp only [N,Matrix.add_apply,Matrix.smul_apply,traceX_30,tRem_30,smul_zero,add_zero]
  intro μ Y y
  have e : FreeBlocks (W+μ • A) := by
    constructor
    · intro i; simp [w.col,a.col]
    intro i; simp [w.row,a.row]
  have v := before_jet (μ:=μ) f d s hd ht ht' h h' g b e y z
  have u : Y+(r • traceX P q V (W+μ • A)+μ • traceK P q V)+r^2 • N =
      Y+(r • traceX P q V W+r^2 • N)+μ • (traceK P q V+r • traceN P q A) := by
    rw [traceX_add_smul,smul_add,smul_add,smul_comm r μ]
    abel
  dsimp only at v
  rw [← u]
  exact v

#print axioms trace_shell

end SP03.Series.JetFrame
end
