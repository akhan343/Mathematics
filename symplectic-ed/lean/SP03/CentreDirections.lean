module
public import SP03.RealCone
public import SP03.Orbit
public import SP03.CentrePaths
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Polynomial symplectic velocities and normal directions span all
data directions at a real centre with zero residual. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
open scoped ComplexOrder ComplexConjugate
variable {m : ℕ} {A B X N : ComplexMat m}

def feasible (A : ComplexMat m) :=
  ∃ P : ℂ → ComplexMat m, PolyMat P ∧ P 0 = A ∧ ∀ t, Sp (1+t • P t)

theorem feasible_zero (m : ℕ) : feasible (0 : ComplexMat m) :=
  ⟨_,.const _,rfl,fun _ => by rw [smul_zero,add_zero]; exact identity_sp _⟩

theorem feasible.add (a : feasible A) (b : feasible B) : feasible (A+B) := by
  obtain ⟨P,p,e,g⟩ := a
  obtain ⟨Q,q,f,h⟩ := b
  refine ⟨_,(p.add q).add (PolyMat.smul .var (p.mul q)),by simp [e,f],fun t => ?_⟩
  have eq : (1+t • P t)*(1+t • Q t) = 1+t • (P t+Q t+t • (P t*Q t)) := by
    rw [Matrix.add_mul,one_mul,Matrix.mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      smul_add,smul_add]
    abel
  rw [← eq,Sp,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (1+t • Q t)ᵀ,
    Matrix.mul_assoc (1+t • Q t)ᵀ,show (1+t • P t)ᵀ*std m ℂ*(1+t • P t) = _ from g t]
  exact h t

theorem feasible.smul (a : feasible A) (c : ℂ) : feasible (c • A) := by
  obtain ⟨P,p,e,g⟩ := a
  have q : PolyMat fun t => P (t*c) := by
    intro i j
    obtain ⟨r,d⟩ := p i j
    exact ⟨r.comp (Polynomial.X * Polynomial.C c),fun t => by
      rw [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,d]⟩
  exact ⟨_,PolyMat.smul (.const c) q,by simp [e],fun t => by rw [smul_smul]; exact g _⟩

theorem feasible.tr (a : feasible A) : feasible Aᵀ := by
  obtain ⟨P,p,e,g⟩ := a
  refine ⟨fun t => (P t)ᵀ,fun i j => p j i,by simp [e],fun t => ?_⟩
  have q : (1+t • P t)ᵀ = 1+t • (P t)ᵀ := by rw [transpose_add,transpose_one,transpose_smul]
  rw [← q,Sp,transpose_transpose,sp_reverse (g t)]

def attainable (x : incident X 0) : Submodule ℂ (ComplexMat m) where
  carrier := {D | ∃ A B N, feasible A ∧ feasible B ∧ incident X N ∧ D = A*X+X*Bᵀ+N}
  zero_mem' := ⟨0,0,0,feasible_zero _,feasible_zero _,x,by simp⟩
  add_mem' := by
    rintro _ _ ⟨A,B,N,a,b,n,rfl⟩ ⟨G,H,M,g,h,w,rfl⟩
    refine ⟨A+G,B+H,N+M,a.add g,b.add h,by simpa using n.combo w 1 1,?_⟩
    rw [Matrix.add_mul,transpose_add,Matrix.mul_add]
    abel
  smul_mem' := by
    rintro c _ ⟨A,B,N,a,b,n,rfl⟩
    refine ⟨c • A,c • B,c • N,a.smul c,b.smul c,by simpa using n.combo x c 0,?_⟩
    rw [smul_add,smul_add,Matrix.smul_mul,transpose_smul,Matrix.mul_smul]

theorem test_normal (x : Xᵀ*std m ℂ*X=0)
    (h : ∀ A, feasible A → pairing N (X*A) = 0) : normalEq X N := by
  refine ⟨x,skew_of_slide_tests _ (fun v => ?_)⟩
  have z : feasible (std m ℂ*vecMulVec v v) := ⟨_,.const _,rfl,slide_line v⟩
  simpa only [pairing,Matrix.mul_assoc] using h _ z

abbrev bar (A : ComplexMat m) := (starRingEnd ℂ).mapMatrix A

theorem normal_bar (p : incident X N) (w : bar X=X) : incident X (bar N) := by
  have c : central (X+N) X := incident_iff.mpr (by rwa [add_sub_cancel_left])
  have d := change_centre (X+N) X (RingHom.id ℂ) (starRingEnd ℂ) c
  rw [map_add,show (starRingEnd ℂ).mapMatrix X=X from w,incident_iff,add_sub_cancel_left] at d
  exact d

theorem attainable_top (x : incident X 0) (w : bar X = X) : attainable x = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro l hl
  obtain ⟨N,rfl⟩ := frobenius_surjective m l
  have t : ∀ V ∈ attainable x, pairing N V = 0 := (Submodule.mem_dualAnnihilator _).mp hl
  have a : incident X N := by
    refine ⟨test_normal x.1.1 (fun A p => t _ ⟨0,Aᵀ,0,feasible_zero _,p.tr,x,by simp⟩),
      test_normal x.2.1 (fun B p => ?_)⟩
    have z := t _ (show Bᵀ*X ∈ attainable x from ⟨Bᵀ,0,0,p.tr,feasible_zero _,x,by simp⟩)
    rw [pairing,← trace_transpose,transpose_mul,transpose_mul,transpose_transpose,
      transpose_transpose,trace_mul_comm]
    exact z
  have z := t (bar N) ⟨0,0,bar N,feasible_zero _,feasible_zero _,normal_bar a w,by simp⟩
  have s : pairing (bar N) N = 0 := by rw [pairing_swap,z]
  have f : N = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp s
  rw [f,map_zero]
  exact Submodule.zero_mem _

end SP03.Series
end
