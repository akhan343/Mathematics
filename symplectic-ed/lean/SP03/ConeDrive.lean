module
public import SP03.ConeIncidence
public import SP03.JetDeformation

/-! Choose the second perturbation independently of the entire incidence curve. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase DiagonalLoss
set_option maxHeartbeats 3000000

variable {d : Idx 4 → ℂ} {X E V L : M} {U Z : HF} {r t q : ℚ} {δ : Derv}

def drive (U : HF) (V : M) (r : ℚ) := U + mono r V

def Still (d : I → ℂ) (X E : M) (U : HF) (δ : Derv) :=
  (∀ i, δ (d i)=0) ∧ md δ X=0 ∧ md δ E=0 ∧ md (differentiate 0 δ) U=0

def Ready (d : I → ℂ) (X E : M) (U : HF) (V : M) :=
  ∀ B : M, ∃ δ : Derv, Still d X E U δ ∧ md δ V=B

theorem ready (d : I → ℂ) (X E : M) (U : HF) : ∃ V, Ready d X E U V := by
  let f : I ⊕ Entry 4 ⊕ Entry 4 ⊕ ℚ × Entry 4 → ℂ :=
    Sum.elim d (Sum.elim (flat X) (Sum.elim (flat E) fun i => flat (part i.1 U) i.2))
  obtain ⟨w,_,a⟩ := supplies (ι:=Entry 4) f
  refine ⟨matrixOf w,fun B => ?_⟩
  obtain ⟨θ,h,k⟩ := a (flat B)
  refine ⟨θ,⟨fun i => h (.inl i), Matrix.ext fun i j => h (.inr (.inl (i,j))),
    Matrix.ext fun i j => h (.inr (.inr (.inl (i,j)))),?_⟩,Matrix.ext fun i j => k (i,j)⟩
  ext i j q
  change (differentiate 0 θ (U i j)).coeff q = 0
  simpa only [coeff_diff,zero_mul,mul_zero,zero_add,add_zero] using
    (show θ ((U i j).coeff q)=0 from h (.inr (.inr (.inr (q,i,j)))))

theorem Ready.joint (a : AlgebraicIndependent ℚ d) (h : Ready d X E U V) :
    AlgebraicIndependent ℚ (Sum.elim d (flat (E+V))) := by
  apply free_independent
  intro w
  obtain ⟨θ,b⟩ := independent_free a (w ∘ Sum.inl)
  obtain ⟨η,l,y⟩ := h (matrixOf (w ∘ Sum.inr) - md θ (E+V))
  refine ⟨θ+η,?_⟩
  rintro (i|⟨i,j⟩)
  · change θ (d i) + η (d i)=_
    rw [l.1,add_zero,b]
    rfl
  change θ ((E+V) i j) + η ((E+V) i j)=_
  have m := congrArg (fun B : M => B i j) (show md η (E+V) = matrixOf (w ∘ Sum.inr) - md θ (E+V) from
    (md_add η E V).trans (by rw [l.2.2.1,zero_add]; exact y))
  change η ((E+V) i j) = w (.inr (i,j)) - θ ((E+V) i j) at m
  rw [m,add_comm,sub_add_cancel]

theorem diff_single (θ : Derv) (r : ℚ) (x : ℂ) :
    differentiate 0 θ (HahnSeries.single r x) = HahnSeries.single r (θ x) := by
  ext q
  by_cases h : r=q
  · subst r; simp [coeff_diff]
  simp [coeff_diff,HahnSeries.coeff_single_of_ne (Ne.symm h)]

theorem Ready.independent (h : Ready d X E U V) (g : F ≃+* ℂ) (r : ℚ) :
    AlgebraicIndependent ℚ (flat (g.mapMatrix (drive U V r))) := by
  apply free_lift
  intro B
  obtain ⟨θ,k,m⟩ := h B
  let R : Derivation ℚ F F := HahnSeries.single (-r) (1:ℂ) • differentiate 0 θ
  have y : md R (drive U V r) = datum B := by
    ext i j : 1
    have z : differentiate 0 θ (U i j)=0 := congrArg (fun A : HF => A i j) k.2.2.2
    have v : θ (V i j)=B i j := congrArg (fun A : M => A i j) m
    change HahnSeries.single (-r) (1:ℂ) * differentiate 0 θ
      (U i j+HahnSeries.single r (V i j))=HahnSeries.single 0 (B i j)
    rw [map_add,z,zero_add,diff_single,v,HahnSeries.single_mul_single,neg_add_cancel,one_mul]
  exact ⟨R,by rw [y]; exact datum_low _,by rw [y,part_data]⟩

theorem free_start (a : AlgebraicIndependent ℚ d) (h : Ready d X E U V)
    (j : DiagPhase.Jet U (diagonal d) E) :
    416 ≤ Nat.card (Esc (drive U V 1)) := by
  let Y := U-datum (diagonal d)+mono 1 V
  have eq : drive U V 1=BoundaryRoute.input d Y := by
    change U + _ = datum _ + (U - _ + _)
    abel
  rw [eq]
  apply Jet.escape_lower one_pos (j.first.add (mono_low 1 V))
  rw [part_add,j.slope,part_mono]
  exact h.joint a

#print axioms ready
#print axioms Ready.independent
#print axioms free_start

end SP03.Series.PoleVariation
end
