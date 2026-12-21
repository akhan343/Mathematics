module
public import SP03.BoundaryRouteLines

/-! For actual critical Hahn poles the moving hyperplane detects the order exactly. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge

variable {d : Idx 4 → ℂ} {V W : ComplexMat 4}
variable {b : Bool} {e t x y z u : ℂ}

theorem mem_cut (s : Sector d W) :
    AlgBridge.line W ∈ cut d V ↔ pairing W V = 0 := by
  constructor
  · rintro ⟨M,_,y,j⟩
    obtain ⟨c,k⟩ := Submodule.span_singleton_eq_span_singleton.mp j
    rw [← k,pairing,transpose_smul,Matrix.smul_mul,trace_smul,
      show (Mᵀ*V).trace=0 from y,smul_zero]
  intro k
  exact ⟨W,s,k,rfl⟩

variable {p q : ℚ} {X Y : Mat 4 F}

theorem direction (c : critical (input d Y) X) (j : low p Y) (v : 0<p)
    (l : low q X) (k : q<0) (w : part q X≠0) (a : AlgebraicIndependent ℚ d) :
    Direction d (part q X) := by
  have r : low 0 (input d Y) := (datum_low _).add (j.mono v.le)
  have m : part 0 (input d Y)=diagonal d := by
    rw [input,part_add,part_data,low_iff.mp j _ v,add_zero]
  obtain ⟨f⟩ := complex_model
  have g := critical_zero_diagonal a ((transport f _ _).mp c) l k.ne ⟨r,m⟩
  have t := Ray.first_orth c r l
  have u := Ray.first_orth (transpose_branch c) r.tr l.tr
  rw [m] at t
  rw [part_transpose,part_transpose,m,diagonal_transpose] at u
  exact ⟨w,Ray.first_central c r l k k,t,u,g,zero_mate a t u,two_rows a t u g w⟩

theorem selection (c : critical (input d Y) X) (j : low p Y) (v : 0<p)
    (l : low q X) (k : q<0) (w : part q X≠0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (n : e*e= -1) (g : std 4 ℂ * AlgBridge.turn b (part q X)=e • AlgBridge.turn b (part q X)) :
    (cut d (part p Y)).ncard=16 ∧
      (AlgBridge.line (part q X) ∈ cut d (part p Y) ↔ q= -p) := by
  have s : Sector d (part q X) :=
    ⟨direction c j v l k w (h.comp Sum.inl Sum.inl_injective),b,e,n,g⟩
  exact ⟨cut_count h,(mem_cut s).trans (resonance c j v l k h w)⟩

end SP03.Series.BoundaryRoute
end
