module
public import SP03.BoundaryRouteValue

/-! Transversality of the perturbation hyperplane on each of the eight conics. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge

variable {d : Idx 4 → ℂ} {V W : ComplexMat 4}
variable {b : Bool} {e t x y z u : ℂ}

open Complex
def form (d : Idx 4 → ℂ) (V : ComplexMat 4) (b : Bool) (e t x y z : ℂ) :=
  pairing (AlgBridge.turn b (family d e t x y z)) V

private theorem fixed_root (δ : Derivation ℚ ℂ ℂ) {x : ℂ}
    (h : δ (x*x)=0) : δ x=0 := by
  by_cases z : x=0
  · simp [z]
  rw [Derivation.leibniz,smul_eq_mul] at h
  exact (mul_eq_zero.mp (add_self_eq_zero.mp h)).resolve_left z

theorem fixed_I (δ : Derivation ℚ ℂ ℂ) : δ I=0 :=
  fixed_root δ (by rw [I_mul_I]; simp)

private theorem stationary (δ : Derivation ℚ ℂ ℂ) (r : ∀ i, δ (d i)=0)
    (n : e*e= -1) (k : t^2=1) (b : Bool)
    (h : δ x=0) (j : δ y=0) (g : δ z=0) :
    md δ (AlgBridge.turn b (family d e t x y z))=0 := by
  have a : δ e=0 := fixed_root δ (by rw [n]; simp)
  have l : δ t=0 := fixed_root δ (by rw [← pow_two,k]; simp)
  have s (i : Fin 4) : δ (scaleRoot d i)=0 := by
    apply fixed_root
    rw [← pow_two,scaleRoot_sq]
    simp [mass,ratio,plus,minus,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,r]
  have q (i j' : Fin 4) : δ (blade t x y z i j')=0 := by
    fin_cases i <;> fin_cases j' <;> simp [blade,six,Derivation.leibniz,h,j,g,l]
  have y' : md δ (family d e t x y z)=0 := by
    ext (i|i) (v|v) <;>
      simp [md,family,blocks_lift d n,pull,undoMat,invB,ratio,plus,minus,div_eq_mul_inv,
        Derivation.leibniz,Derivation.leibniz_inv,r,s,a,q]
  cases b
  · exact y'
  exact congrArg Matrix.transpose y' |>.trans transpose_zero

theorem slope (δ : Derivation ℚ ℂ ℂ) (r : ∀ i, δ (d i)=0)
    {i j : Idx 4} (l : md δ V=Matrix.single i j 1)
    (n : e*e= -1) (k : t^2=1) (b : Bool)
    (hx : δ x=0) (hy : δ y=0) (hz : δ z=0) :
    δ (form d V b e t x y z)=AlgBridge.turn b (family d e t x y z) i j := by
  rw [form,md_pairing,stationary δ r n k b hx hy hz,l,pairing,transpose_zero,
    Matrix.zero_mul,trace_zero,zero_add,pairing,trace_mul_comm,trace_single_mul,
    one_smul,transpose_apply]

abbrev topCoeff (d : Idx 4 → ℂ) (V : ComplexMat 4) (b : Bool) (e t : ℂ) :=
  form d V b e t (-1) I 0
abbrev middle (d : Idx 4 → ℂ) (V : ComplexMat 4) (b : Bool) (e t : ℂ) :=
  form d V b e t 0 0 1
abbrev bottom (d : Idx 4 → ℂ) (V : ComplexMat 4) (b : Bool) (e t : ℂ) :=
  form d V b e t 1 I 0

theorem top_ne (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (n : e*e= -1) (k : t^2=1) (b : Bool) : topCoeff d V b e t≠0 := by
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  obtain ⟨δ,r,l⟩ := vary h (Matrix.single (.inl 3) (.inl 1) 1)
  have w := slope δ r l n k b (x:= -1) (z:=0) (by simp) (fixed_I δ) (by simp)
  intro j
  rw [show form d V b e t (-1) I 0=0 from j,map_zero] at w
  exact I_ne_zero ((second_zero a n k b _ _ _).mp w.symm)

theorem discr_ne (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (n : e*e= -1) (k : t^2=1) (b : Bool) :
    middle d V b e t ^ 2 - topCoeff d V b e t * bottom d V b e t≠0 := by
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  obtain ⟨δ,r,l⟩ := vary h (Matrix.single (.inl 3) (.inl 0) 1)
  have w : δ (topCoeff d V b e t)=0 :=
    (slope δ r l n k b (by simp) (fixed_I δ) (by simp)).trans
      ((first_zero a n b _ _ _ _).mpr rfl)
  have y : δ (bottom d V b e t)=0 :=
    (slope δ r l n k b (by simp) (fixed_I δ) (by simp)).trans
      ((first_zero a n b _ _ _ _).mpr rfl)
  have j : δ (middle d V b e t)≠0 := by
    rw [middle,slope δ r l n k b (by simp) (by simp) (by simp)]
    exact fun g => one_ne_zero ((first_zero a n b _ _ _ _).mp g)
  intro p
  have u := congrArg δ (sub_eq_zero.mp p)
  rw [pow_two,Derivation.leibniz,Derivation.leibniz,w,y,smul_zero,smul_zero,add_zero,smul_eq_mul] at u
  have v := (mul_eq_zero.mp (add_self_eq_zero.mp u)).resolve_right j
  exact j (by rw [v,map_zero])

end SP03.Series.BoundaryRoute
end
