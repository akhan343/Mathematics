module
public import SP03.JetTraceTiltEval
public import SP03.JetTraceTransfer
public import SP03.JetFourthActionBefore

/-! Unit normalization and bounded rest term of the cubic-pole expansion. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open Jet

theorem tSweep_shape {P T V W Y : M ℂ} (s : Shape P) (t : FreeBlocks T)
    (v : FreeBlocks V) (w : FreeBlocks W) (y : FreeBlocks Y) :
    Shape (tSweep P T V W Y) := by
  constructor
  · intro i
    change cubic P T V W i 0 + parameter^4 • putB (Y i 0) = _
    rw [(cubic_shape s t v w).col,y.col,map_zero,smul_zero,add_zero]
  intro i
  change cubic P T V W 3 i + parameter^4 • putB (Y 3 i) = _
  rw [(cubic_shape s t v w).row,y.row,map_zero,smul_zero,add_zero]

theorem tRem_30 (P : M ℂ) (S z a : B ℂ) : tRem P S z a 0 1 1 3 0 = 0 := by
  simp only [tRem,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply]
  simp [tZero,corner,normTilt,liftBoth,regBend,topAdjust,Fin.sum_univ_succ]

theorem tOverTop {P₀ : M ℂ} {P : M F} {G : B F} (p : OverM P₀ P) (g : Over₂ 1 G) :
    OverM P₀ (topAdjust P G) := by
  intro i j
  by_cases v : i=0
  · subst i
    change Over₂ (P₀ 0 j) (Gᵀ * P 0 j)
    simpa only [transpose_one,Matrix.one_mul] using g.tr.mul (p 0 j)
  simpa only [topAdjust,Matrix.of_apply,v,↓reduceIte] using p i j

theorem tRest {P₀ : M ℂ} {P : M F} {S₀ z₀ a₀ : B ℂ} {S z a : B F} {r : F} {c : ℂ}
    (p : OverM P₀ P) (u : Over₂ S₀ S) (v : Over₂ z₀ z) (w : Over₂ a₀ a)
    (e : OverCoeff c r) : low 0 (join (regRest P S z a parameter r)) ∧
      (∀ j, regRest P S z a parameter r 0 j = 0) := by
  have o := (((p 2 2).add ((p 1 1).sub (v.mul w)).tr).add (u.mul (p 1 2))).half
  have h := Tri.param.over
  have sq := h.mul h
  rw [← pow_two,← pow_two] at sq
  have cub := sq.mul h
  have qua := cub.mul h
  rw [← pow_succ,← pow_succ] at cub
  rw [← pow_succ,← pow_succ,← pow_succ,← pow_succ] at qua
  have m : OverM (regRest P₀ S₀ z₀ a₀ 0 c) (regRest P S z a parameter r) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Over₂.zero
    · exact Over₂.zero
    · exact Over₂.zero
    · exact Over₂.zero
    · exact Over₂.zero
    · exact v
    · exact Over₂.one.scale h
    · exact Over₂.zero
    · exact o.scale h
    · exact (u.mul v).sub (Over₂.one.scale h)
    · exact u.scale h
    · exact Over₂.zero
    · exact (((Over₂.k.mul v).mul u).mul v).scale (e.mul sq)
    · exact ((Over₂.k.mul o.tr).mul v).scale (e.mul cub)
    · exact (Over₂.k.mul o.tr).scale (e.mul qua)
    exact Over₂.k.scale (e.mul qua)
  exact ⟨(over_join.mp m).1,fun i => by fin_cases i <;> rfl⟩

theorem tCorner_tri {P T V : M ℂ} {D : M F} {S z a S₁ z₁ a₁ S₂ z₂ a₂ : B ℂ}
    {X Y Z : B F} (p : TriM D P T V) (x : TriB X S S₁ S₂) (y : TriB Y z z₁ z₂)
    (g : TriB Z a a₁ a₂) :
    ∃ U W, TriB (tCorner D X Y Z parameter) (tCorner P S z a 0) U W := by
  have o := (((p 2 2).add ((p 1 1).sub (y.mul g)).tr).add (x.mul (p 1 2))).half
  have b := (o.tr.mul ((y.add y).sub_step (p 1 3))).pre_k
  unfold tCorner
  rw [zero_smul,sub_zero]
  exact ⟨_,_,b⟩

theorem tNorm_tri {C : B F} {A V W : B ℂ} {ρ : F} {r μ : ℂ}
    (c : TriB C A V W) (p : Tri ρ r μ 0) :
    TriB (1+(ρ*parameter^2) • C) 1 0 (r • A) := by
  have x := TriB.one.add (c.scale p).step.step
  rwa [smul_smul,smul_smul,← sq,mul_comm (parameter^2),zero_add,add_zero,zero_add] at x

theorem tRate_tri (r μ : ℂ) :
    Tri (DiagPole.cst r + parameter * DiagPole.cst μ) r μ 0 := by
  simpa only [zero_mul,one_mul,mul_zero,add_zero,zero_add] using
    (Tri.const r).add (Tri.param.mul (Tri.const μ))

end SP03.Series.JetFrame
end
