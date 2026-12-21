module
public import SP03.Feedback

/-! Critical points on s • Sp near the zero matrix. Every point
in a fixed ball is accounted for, without a prior bound on Y/s. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Filter Topology
variable {m : ℕ}

theorem OnOpen.near {P : Coords m → Prop} (h : OnOpen P) :
    OnOpen fun u => ∀ᶠ v in 𝓝 u, P v := by
  obtain ⟨p,n,e⟩ := h
  refine ⟨p,n,fun u hu => ?_⟩
  exact ((MvPolynomial.continuous_eval p).continuousAt.eventually_ne
    (x:=u) hu).mono e

def linearEq (u x : Coords m) := flat (linearSystem (matrixOf u) (matrixOf x))

theorem linearEq_zero (u x : Coords m) : linearEq u x = 0 ↔ linearCrit (matrixOf u) (matrixOf x) :=
  (show linearEq u x = 0 ↔ linearSystem (matrixOf u) (matrixOf x) = 0 from
    ⟨fun e => congrArg matrixOf e,fun e => by rw [linearEq,e]; rfl⟩).trans (linear_system_iff _ _)

theorem linearEq_smooth (m : ℕ) :
    ContDiff ℂ ⊤ fun p : Coords m × Coords m => linearEq p.1 p.2 := by
  apply contDiff_pi.mpr
  intro i
  simp only [linearEq,flat,linearSystem,gram,symPart,matrixOf,Matrix.mul_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply]
  fun_prop

theorem vertex_list (m : ℕ) : OnOpen fun u : Coords m => VertexList linearEq u (2^m) := by
  have count := (generic_linear_count m).mono fun u c => show
      Nonempty ({x // linearEq u x = 0} ≃ Fin (2^m)) from by
    obtain ⟨e⟩ := c
    exact ⟨(Equiv.subtypeEquiv
      (⟨matrixOf,flat,flat_matrix,matrix_flat⟩ : Coords m ≃ ComplexMat m)
      (linearEq_zero u)).trans e⟩
  apply (count.near.and (generic_linear_simple m)).mono
  rintro u ⟨k,h⟩
  apply uniform_branches (linearEq_smooth m) _ k
  intro z hz y
  obtain ⟨H,eq⟩ := (h _ ((linearEq_zero _ _).mp hz)).2 (matrixOf y)
  refine ⟨flat H,?_⟩
  have d := linear_deriv (matrixOf u) (matrixOf z) H
  rw [eq] at d
  exact d

def scaledCritical (U : ComplexMat m) (s : ℂ) (Y : ComplexMat m) :=
  Yᵀ * std m ℂ * Y = s^2 • std m ℂ ∧
  ∀ H, lie H → pairing (U-Y) (Y*H) = 0

theorem scaled_iff (u : Coords m) {s : ℂ} (ne : s ≠ 0) (x : Coords m) :
    scaledCritical (matrixOf u) s (s • matrixOf x) ↔ feedback linearEq u s x = 0 := by
  rw [feedback,linearEq_zero]
  change _ ↔ Sp (matrixOf x) ∧ ∀ H, lie H →
    pairing (matrixOf u - s • matrixOf x) (matrixOf x * H) = 0
  simp only [scaledCritical,Sp,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    pow_two,pairing,trace_smul,smul_eq_mul,smul_right_inj (mul_ne_zero ne ne),
    mul_eq_zero,ne,false_or]

def VertexBranches (u : Coords m) : Prop :=
  ∃ (ε : ℝ) (b : Fin (2^m) → ℂ → Coords m), 0 < ε ∧ (∀ i, AnalyticAt ℂ (b i) 0) ∧
    Function.Injective (fun i => b i 0) ∧
    (∀ x, linearCrit (matrixOf u) (matrixOf x) ↔ ∃ i, x = b i 0) ∧
    ∀ᶠ s in 𝓝[≠] (0:ℂ),
      Function.Injective (fun i => s • matrixOf (b i s)) ∧
      ∀ Y, (‖flat Y‖ < ε ∧ scaledCritical (matrixOf u) s Y) ↔
        ∃ i, Y = s • matrixOf (b i s)

theorem vertex_branches (m : ℕ) : OnOpen (VertexBranches (m:=m)) := by
  apply (vertex_list m).mono
  rintro u ⟨ε,b,pos,an,h⟩
  obtain ⟨inj,zero⟩ := h.self_of_nhds
  refine ⟨ε,b,pos,an,inj,?_,?_⟩
  · intro x
    simpa [feedback,linearEq_zero,pos] using zero x
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ns
  have ne : s ≠ 0 := ns
  refine ⟨fun _ _ e => hs.1 (matrixOf_inj ((smul_right_injective _ ne) e)),?_⟩
  intro Y
  let x := s⁻¹ • flat Y
  have eq : Y = s • matrixOf x := by
    change Y = s • (s⁻¹ • Y)
    exact (smul_inv_smul₀ ne Y).symm
  rw [eq,scaled_iff u ne,flat_smul,flat_matrix,hs.2]
  simp only [smul_right_inj ne,matrixOf_inj.eq_iff]

end SP03
end
