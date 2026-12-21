module
public import SP03.RayComplex

/-! A rational function on the original group with one matrix variable and no external scale. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

variable {m : ℕ} {D Z : ComplexMat m} {t s : ℂ}

def RationalCritical (D : ComplexMat m) (t : ℂ) (Z : ComplexMat m) :=
  Sp Z ∧ pairing Z Z≠t ∧ ∀ H, lie H →
    (pairing Z Z-t)*pairing D (Z*H)=2*pairing D Z*pairing Z (Z*H)

theorem scaled_equation (D Z : ComplexMat m) (s t : ℂ) :
    value (s • D) Z=t+pairing D D*s^2 ↔ pairing Z Z-2*s*pairing D Z=t := by
  have h : value (s • D) Z =
      (pairing Z Z-2*s*pairing D Z)+pairing D D*s^2 := by
    conv_lhs => rw [value,pairing,transpose_sub,transpose_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      trace_sub,trace_sub,trace_sub,trace_smul,trace_smul,trace_smul,trace_smul]
    have k := pairing_swap D Z
    unfold pairing at k ⊢
    simp only [smul_eq_mul]
    rw [k]
    ring
  rw [h,add_left_inj]

theorem tangent_scale (D Z V : ComplexMat m) (s : ℂ) :
    pairing (s • D-Z) V=0 ↔ s*pairing D V = pairing Z V := by
  rw [pairing,transpose_sub,transpose_smul,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,
    smul_eq_mul,sub_eq_zero]
  rfl

theorem slice_nonzero (j : Joint D t) (c : critical (s • D) Z)
    (b : pairing Z Z-2*s*pairing D Z=t) : pairing D Z≠0 := by
  unfold Joint at j
  obtain ⟨d,g⟩ := independent_free j (fun i => i.elim 1 (fun _ => 0))
  have e : md d D=0 := Matrix.ext fun k l => g (some (k,l))
  have f : d t=1 := g none
  obtain ⟨H,u,v⟩ := md_tangent d c.1
  have w := (tangent_scale _ _ _ _).mp (c.2 H u)
  intro y
  have k := congrArg d b
  rw [f,map_sub,md_pairing,Derivation.leibniz,md_pairing,e,v,pairing_swap (Z*H) Z,
    ← w,y,smul_eq_mul,smul_eq_mul,show pairing (0 : ComplexMat m) Z=0 by simp [pairing]] at k
  apply zero_ne_one (α:=ℂ)
  linear_combination k

theorem ratio_nonzero (a : AlgebraicIndependent ℚ (flat D)) (hm : 0<m)
    (r : RationalCritical D t Z) : pairing D Z≠0 := by
  intro k
  have y : Z=0 := by
    ext i j
    obtain ⟨d,g⟩ := independent_free a (flat (Matrix.single i j 1))
    have u : md d D=Matrix.single i j 1 := Matrix.ext fun p q => g (p,q)
    obtain ⟨H,h,w⟩ := md_tangent d r.1
    have l := r.2.2 H h
    rw [k,mul_zero,zero_mul] at l
    have z := (mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr r.2.1)
    have v := congrArg d k
    rw [md_pairing,u,w,z,add_zero,map_zero,pairing_swap,pairing,trace_mul_comm,trace_single_mul,
      one_smul,transpose_apply] at v
    exact v
  have u := r.1
  rw [Sp,y,transpose_zero,zero_mul,zero_mul] at u
  let i : Fin m := ⟨0,hm⟩
  have h := congrArg (fun M : ComplexMat m => M (.inl i) (.inr i)) u
  simp [std_blocks] at h


theorem on_slice (j : Joint D t) (c : critical (s • D) Z)
    (w : value (s • D) Z=t+pairing D D*s^2) : RationalCritical D t Z := by
  have b := (scaled_equation D Z s t).mp w
  have p := slice_nonzero j c b
  have e : pairing Z Z-t=2*s*pairing D Z := by linear_combination b
  have n : s≠0 := by
    rintro rfl
    rw [zero_smul] at c
    rw [mul_zero,zero_mul,sub_zero] at b
    have d : IsAlgebraic ℚ t := by
      rw [← b,constant_iff]
      intro d
      have l := symplectic_envelope c d
      rw [md_nil,pairing,Matrix.mul_zero,trace_zero,mul_zero,value,sub_zero] at l
      exact l
    unfold Joint at j
    exact j.transcendental none d
  refine ⟨c.1,sub_ne_zero.mp (e.symm ▸ mul_ne_zero (mul_ne_zero two_ne_zero n) p),?_⟩
  intro H h
  have k := (tangent_scale _ _ _ _).mp (c.2 H h)
  rw [e,← k]
  ring

def ratioScale (D : ComplexMat m) (t : ℂ) (Z : ComplexMat m) :=
  (pairing Z Z-t)/(2*pairing D Z)

theorem from_ratio (j : Joint D t) (hm : 0<m) (r : RationalCritical D t Z) :
    critical (ratioScale D t Z • D) Z ∧
      value (ratioScale D t Z • D) Z=t+pairing D D*(ratioScale D t Z)^2 := by
  have n := ratio_nonzero j.independent hm r
  have q : 2*pairing D Z≠0 := mul_ne_zero two_ne_zero n
  rw [scaled_equation]
  refine ⟨⟨r.1,fun H h => ?_⟩,?_⟩
  · rw [tangent_scale,ratioScale,div_mul_eq_mul_div,div_eq_iff q,mul_comm (pairing Z _)]
    exact r.2.2 H h
  rw [mul_right_comm,ratioScale,mul_div_cancel₀ _ q]
  abel

theorem ratio_count (j : Joint D t) (hm : 0<m) :
    ∃ n, Nonempty ({Z // RationalCritical D t Z} ≃ Fin n) ∧ n+2^m=2*edDegree m := by
  let e : Slice D (pairing D D) t ≃ {Z // RationalCritical D t Z} :=
    { toFun w := ⟨w.val.2,on_slice j w.property.1 w.property.2⟩
      invFun z := ⟨(ratioScale D t z.val,z.val),from_ratio j hm z.property⟩
      right_inv _ := rfl
      left_inv w := by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        have b := (scaled_equation D w.val.2 w.val.1 t).mp w.property.2
        have n := slice_nonzero j w.property.1 b
        change ratioScale D t w.val.2=w.val.1
        rw [ratioScale,div_eq_iff (mul_ne_zero two_ne_zero n)]
        linear_combination b }
  obtain ⟨n,⟨f⟩,k⟩ := origin_level j hm
  exact ⟨n,⟨e.symm.trans f⟩,k⟩

end SP03.Series.Ray
end
