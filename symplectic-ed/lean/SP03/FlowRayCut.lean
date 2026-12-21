module
public import SP03.FlowPoleSeven

/-! Equivariance of the standard conic and its transverse hyperplane
section under field automorphisms fixing three coefficient matrices. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix AlgBridge BoundaryRoute
set_option maxHeartbeats 2200000
variable {d : I → ℂ} {f : ℂ ≃+* ℂ} {V : M}

def cutA (d : I → ℂ) : M := family d Complex.I 1 (-1) Complex.I 0
def cutB (d : I → ℂ) : M := family d Complex.I 1 0 0 1
def cutC (d : I → ℂ) : M := family d Complex.I 1 1 Complex.I 0

def CutFixed (d : I → ℂ) (f : ℂ ≃+* ℂ) : Prop :=
  f.mapMatrix (cutA d) = cutA d ∧ f.mapMatrix (cutB d) = cutB d ∧
    f.mapMatrix (cutC d) = cutC d

theorem chart_coeff (d : I → ℂ) (u : ℂ) :
    chart d Complex.I 1 u = u^2 • cutA d + (2*u) • cutB d + cutC d := by
  have w : blade 1 (1-u^2) (Complex.I*(1+u^2)) (2*u) =
      u^2 • blade 1 (-1) Complex.I 0 + (2*u) • blade 1 0 0 1 + blade 1 1 Complex.I 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blade,six] <;> ring
  simp only [chart,cutA,cutB,cutC,family,w,AlgBridge.lift,pull,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem map_chart (h : CutFixed d f) (u : ℂ) :
    f.mapMatrix (chart d Complex.I 1 u) = chart d Complex.I 1 (f u) := by
  have v (c : ℂ) (A : M) : f.mapMatrix (c • A) = f c • f.mapMatrix A := by
    ext i j
    exact map_mul f c (A i j)
  rw [chart_coeff,chart_coeff,map_add,map_add,v,v,map_pow,map_mul,map_ofNat,h.1,h.2.1,h.2.2]

theorem cut_pair (f : ℂ ≃+* ℂ) (V W : M) (w : f.mapMatrix W=W) :
    pairing W (f.mapMatrix V)=f (pairing W V) := by
  have h : pairing (f.mapMatrix W) (f.mapMatrix V) = f (pairing W V) := by
    simp [pairing,trace,Matrix.mul_apply]
  rwa [w] at h

theorem simpleCut_iff (d : I → ℂ) (V : M) (u : ℂ) :
    SimpleCut d V u ↔
      pairing (cutA d) V ≠ 0 ∧
      pairing (cutB d) V ^ 2 - pairing (cutA d) V * pairing (cutC d) V ≠ 0 ∧
      u^2 * pairing (cutA d) V + (2*u) * pairing (cutB d) V + pairing (cutC d) V = 0 := Iff.rfl

theorem map_simpleCut (h : CutFixed d f) (V : M) (u : ℂ) :
    SimpleCut d V u ↔ SimpleCut d (f.mapMatrix V) (f u) := by
  rw [simpleCut_iff,simpleCut_iff,cut_pair f V _ h.1,cut_pair f V _ h.2.1,
    cut_pair f V _ h.2.2]
  simp only [← map_pow,← map_mul,← map_sub,map_ne_zero_iff f f.injective]
  rw [← map_ofNat f 2,← map_mul,← map_mul,← map_add,← map_add,map_eq_zero_iff f f.injective,map_ofNat]

/-- The nonempty simple cut always consists of exactly two distinct points. -/
theorem simpleCut_size (a : pairing (cutA d) V ≠ 0)
    (b : pairing (cutB d) V ^ 2 - pairing (cutA d) V * pairing (cutC d) V ≠ 0) :
    {u : ℂ | SimpleCut d V u}.ncard=2 := by
  have t : {u : ℂ | SimpleCut d V u} =
      Set.range (BoundaryRoute.root (pairing (cutA d) V) (pairing (cutB d) V) (pairing (cutC d) V)) := by
    ext u
    rw [Set.mem_ofPred,simpleCut_iff,root_iff a]
    exact ⟨fun q => q.2.2,fun q => ⟨a,b,q⟩⟩
  rw [t,Set.ncard_range_of_injective (root_inj a b)]
  simp

theorem simpleCut_two (h : Clear d V) : {u : ℂ | SimpleCut d V u}.ncard=2 := by
  have t := h (false,true,true)
  simp only [infinity,test,phaseBit,show signBit true=1 from rfl,one_mul] at t
  exact simpleCut_size t.1 t.2

theorem simpleCut_le_two (d : I → ℂ) (V : M) : {u : ℂ | SimpleCut d V u}.ncard≤2 := by
  rcases Set.eq_empty_or_nonempty {u : ℂ | SimpleCut d V u} with h|⟨u,h⟩
  · simp [h]
  have k := (simpleCut_iff d V u).mp h
  exact (simpleCut_size k.1 k.2.1).le

end SP03.Series.DiagPhase.FlowPole
end
