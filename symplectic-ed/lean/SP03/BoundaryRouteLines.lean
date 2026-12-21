module
public import SP03.BoundaryRoutePatch

/-! Exactly sixteen possible projective lines after the resonant hyperplane cut. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge

variable {d : Idx 4 → ℂ} {V W : ComplexMat 4}
variable {b : Bool} {e t x y z u : ℂ}

def candidate (d : Idx 4 → ℂ) (V : ComplexMat 4) (w : Choices) :=
  projective d w.1 (phaseBit w.2.1) (signBit w.2.2.1)
    (solution d V w.1 (phaseBit w.2.1) (signBit w.2.2.1) w.2.2.2)

def cut (d : Idx 4 → ℂ) (V : ComplexMat 4) :=
  {p | ∃ W, Sector d W ∧ pairing W V=0 ∧ AlgBridge.line W=p}

theorem lines_inj (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    Function.Injective (fun w : Choices => AlgBridge.line (candidate d V w)) := by
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  rintro ⟨b,e,t,i⟩ ⟨b',e',t',i'⟩ r
  obtain ⟨c,k⟩ := Submodule.span_singleton_eq_span_singleton.mp r.symm
  obtain ⟨u,v,x,y,_⟩ := projective_injective a (sq_phase e) (sq_sign t) (sq_phase e')
    (sq_sign t') (b:=b) (b':=b') (c:=(c : ℂ)) (u:=solution d V b (phaseBit e) (signBit t) i)
    (v:=solution d V b' (phaseBit e') (signBit t') i') k.symm
  obtain rfl := u
  obtain rfl := phaseBit_inj v
  obtain rfl := signBit_inj x
  obtain rfl := solution_inj h (sq_phase e) (sq_sign t) b y
  rfl

theorem candidate_cut (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (w : Choices) :
    Sector d (candidate d V w) ∧ pairing (candidate d V w) V=0 := by
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  obtain ⟨b,e,t,i⟩ := w
  let U := solution d V b (phaseBit e) (signBit t) i
  have p := projective_direction a (sq_phase e) (sq_sign t) b U
  refine ⟨⟨p.1,b,_,sq_phase e,?_⟩,
    (projective_iff h (sq_phase e) (sq_sign t) b U).mpr ⟨i,rfl⟩⟩
  change std 4 ℂ * AlgBridge.turn b (AlgBridge.turn b _) =
    phaseBit e • AlgBridge.turn b (AlgBridge.turn b (chart d (phaseBit e) (signBit t) U))
  rw [turn_turn]
  exact (chart_direction a (sq_phase e) (sq_sign t) U).2

theorem lines_range (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    cut d V=Set.range (fun w : Choices => AlgBridge.line (candidate d V w)) := by
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  ext p
  constructor
  · rintro ⟨W,k,j,rfl⟩
    obtain ⟨b,e,t,x,y,z,n,g,q,r,rfl⟩ := decompose a k
    obtain ⟨c,u,w,l⟩ := affine h n g q r j
    rw [l,pairing,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul] at j
    obtain ⟨i,rfl⟩ := (projective_iff h n g b u).mp ((mul_eq_zero.mp j).resolve_left w)
    obtain ⟨s,rfl⟩ := phase_exists n
    obtain ⟨v,rfl⟩ := sign_exists g
    exact ⟨(b,s,v,i),Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 c w,l.symm⟩⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,(candidate_cut h w).1,(candidate_cut h w).2,rfl⟩

theorem cut_count (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) : (cut d V).ncard=16 := by
  rw [lines_range h,Set.ncard_range_of_injective (lines_inj h)]
  simp [Choices]

end SP03.Series.BoundaryRoute
end
