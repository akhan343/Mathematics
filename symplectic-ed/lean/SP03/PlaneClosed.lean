module
public import SP03.PlaneResidual

/-! Closedness of the residual obstruction and of the central equations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


def Blocked (R : ComplexMat m) := ∃ W, W≠0 ∧ obstructs R W

theorem obstruct_scale {R W : ComplexMat m} (g : obstructs R W) (t : ℂ) :
    obstructs R (t • W) := by
  simp only [obstructs,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,g.1,g.2.1,g.2.2,
    smul_zero,and_self]

open Metric
abbrev UnitDir (m : ℕ) := ↥(sphere (0:Coords m) 1)

theorem blocked_iff (R : ComplexMat m) :
    Blocked R ↔ ∃ w : UnitDir m, obstructs R (matrixOf w.val) := by
  constructor
  · rintro ⟨W,e,g⟩
    have ne : flat W ≠ 0 := fun t => e (Matrix.ext fun i j => congrFun t (i,j))
    let z : ℂ := (‖flat W‖:ℂ)⁻¹
    have h : z • flat W ∈ sphere (0:Coords m) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul]
      simp only [z,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)
    exact ⟨⟨_,h⟩,obstruct_scale g z⟩
  · rintro ⟨w,g⟩
    refine ⟨_,?_,g⟩
    intro e
    have r : w.val=0 := funext fun i => congrArg (fun A => A i.1 i.2) e
    have t := w.property
    rw [r,mem_sphere,dist_self] at t
    exact zero_ne_one t

theorem closed_blocked (m : ℕ) : IsClosed {R : ComplexMat m | Blocked R} := by
  let P := {p : ComplexMat m × UnitDir m | obstructs p.1 (matrixOf p.2.val)}
  have c : Continuous (fun p : ComplexMat m × UnitDir m => matrixOf p.2.val) :=
    c_matrix.comp (continuous_subtypeVal.comp continuous_snd)
  have v : IsClosed P := by
    unfold P obstructs Pencil.M
    simp only [Set.ofPred_and]
    apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
    apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have k : {R : ComplexMat m | Blocked R}=Prod.fst '' P := by
    ext R
    rw [Set.mem_ofPred_eq,blocked_iff]
    exact ⟨fun ⟨w,t⟩ => ⟨⟨R,w⟩,t,rfl⟩,by rintro ⟨⟨x,w⟩,g,rfl⟩; exact ⟨w,g⟩⟩
  rw [k]
  exact isClosedMap_fst_of_compactSpace P v

def candidate (U X : ComplexMat m) := central U X ∧ X.rank ≤ 2 ∧ Blocked (U-X)
theorem candidate_closed (m : ℕ) :
    IsClosed {p : ComplexMat m × ComplexMat m | candidate p.1 p.2} := by
  have c : IsClosed {p : ComplexMat m × ComplexMat m | central p.1 p.2} := by
    simp only [incident_iff,incident,normalEq,skew,Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals exact isClosed_eq (by fun_prop) (by fun_prop)
  simp only [candidate,Set.ofPred_and]
  exact c.inter (((Matrix.isClosed_setOfPred_rank_le 2).preimage continuous_snd).inter
    ((closed_blocked m).preimage (continuous_fst.sub continuous_snd)))

theorem candidate_of {α : Type} {l : Filter α} [l.NeBot] {u z : α → ComplexMat m}
    (hu : Tendsto u l (𝓝 U)) (hz : Tendsto z l (𝓝 X))
    (s : ∀ᶠ i in l, central (u i) (z i) ∧ (z i).rank=2) : candidate U X :=
  (candidate_closed m).mem_of_tendsto (hu.prodMk_nhds hz) (s.mono fun _ h =>
    ⟨h.1,h.2.le,residual_obstruction h.1 h.2⟩)

end SP03.Series.Gauge.Plane
end

