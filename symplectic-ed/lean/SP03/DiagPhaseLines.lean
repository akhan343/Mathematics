module
public import SP03.DiagPhaseLabels

/-! The 144 fixed projective lines at stationary or trace values. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

abbrev Index := Bool × Bool × Bool × Label
variable {d : I → ℂ}

def raw (d : I → ℂ) (e t : Bool) (i : Label) :=
  let p := xyz (data d) i
  family d (phaseBit e) (signBit t) p.1 p.2.1 p.2.2

def lead (d : I → ℂ) (j : Index) :=
  AlgBridge.turn j.1 (raw d j.2.1 j.2.2.1 j.2.2.2)

theorem valid (a : AlgebraicIndependent ℚ d) (e t : Bool) (i : Label) :
    Direction d (raw d e t i) ∧ std 4 ℂ * raw d e t i=phaseBit e • raw d e t i := by
  apply (conic_direction_iff a (sq_phase e)).mpr
  exact ⟨_,_,_,_,sq_sign t,conic _ i,nonzero _ i,rfl⟩

theorem equiv_raw (a : AlgebraicIndependent ℚ d) {e t f r : Bool} {i j : Label} {c : ℂ}
    (cn : c ≠ 0) (h : raw d e t i = c • raw d f r j) : e=f ∧ t=r ∧ i=j := by
  obtain ⟨w,m⟩ := valid a e t i
  have l := (valid a f r j).2
  have eq : e=f := phaseBit_inj (smul_left_injective ℂ w.nz (by
    change phaseBit e • raw d e t i=phaseBit f • raw d e t i
    rw [← m,h,Matrix.mul_smul,l,smul_comm]))
  subst f
  have lin (A : ComplexMat 4) : AlgBridge.normalize d (core d (c • A))=c • AlgBridge.normalize d (core d A) := by
    rw [AlgBridge.normalize,AlgBridge.normalize,core,core,show AlgBridge.corner (c • A)=c • AlgBridge.corner A from rfl,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul]
  have g := congrArg (fun A => AlgBridge.normalize d (core d A)) h
  dsimp only [raw] at g
  rw [lin,recover a (sq_phase e),recover a (sq_phase e)] at g
  have x : (xyz (data d) i).1=c*(xyz (data d) j).1 := congrArg (fun A => A 0 1) g
  have y : (xyz (data d) i).2.1=c*(xyz (data d) j).2.1 := congrArg (fun A => A 0 2) g
  have u : c=1 := by
    rcases normed (data d) i with b|⟨b,B⟩ <;> rcases normed (data d) j with p|⟨p,P⟩
    · simpa [b,p] using x.symm
    · simp [b,p] at x
    · simp [b,p] at x
      exact (cn x.symm).elim
    simpa [B,P] using y.symm
  rw [u,one_smul] at g
  obtain ⟨l',x',y',z'⟩ := blade_inj (nonzero _ i) g
  exact ⟨rfl,signBit_inj l',xyz_inj (generic a) (Prod.ext x' (Prod.ext y' z'))⟩

theorem separate (a : AlgebraicIndependent ℚ d) :
    Function.Injective fun i => line (lead d i) := by
  rintro ⟨o,e,t,i⟩ ⟨p,f,r,j⟩ h
  obtain ⟨c,k⟩ := Submodule.span_singleton_eq_span_singleton.mp h.symm
  have y := congrArg (AlgBridge.turn p) k.symm
  change AlgBridge.turn p (AlgBridge.turn o (raw d e t i)) =
    AlgBridge.turn p ((c : ℂ) • AlgBridge.turn p (raw d f r j)) at y
  rw [AlgBridge.turn_scale,AlgBridge.turn_turn] at y
  by_cases x : o=p
  · subst p
    rw [AlgBridge.turn_turn] at y
    obtain ⟨rfl,rfl,rfl⟩ := equiv_raw a c.ne_zero y
    rfl
  have u (A : ComplexMat 4) : AlgBridge.turn p (AlgBridge.turn o A)=Aᵀ := by
    cases o <;> cases p <;> simp_all only [AlgBridge.turn,ite_true,Bool.false_eq_true,ite_false,not_true_eq_false]
  rw [u] at y
  obtain ⟨w,m⟩ := valid a e t i
  have l := (valid a f r j).2
  exact (independent_of_transpose a (sq_phase e) m w (sq_phase f)
    (by rw [y,Matrix.mul_smul,l,smul_comm])).elim

theorem fixed_count (a : AlgebraicIndependent ℚ d) :
    (Set.range fun i => line (lead d i)).ncard=144 := by
  rw [Set.ncard_range_of_injective (separate a)]
  simp [Index,Label]

end SP03.Series.DiagPhase
end
