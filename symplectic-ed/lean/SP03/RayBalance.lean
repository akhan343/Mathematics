module
public import SP03.RayPairing

/-! An Euler identity at the first exponents of a critical branch. No ramification or truncation assumptions are needed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

variable {m : ℕ} {p q : ℚ} {U X : Mat m F}

theorem first_orth (c : critical U X) (b : low p U) (l : low q X) :
    Orth (part p U) (part q X) := by
  have k := lead_bal (orth (balance_critical c)) ((b.tr.mul l).sub
    (show low (p+q) (Xᵀ*U) by rw [add_comm]; exact l.tr.mul b))
  rw [part_sub,part_mul b.tr l,add_comm p q,part_mul l.tr b,part_transpose,part_transpose] at k
  exact k

theorem first_central (c : critical U X) (b : low p U) (l : low q X) (v : q<p) (t : q<0) :
    central 0 (part q X) := by
  have h {A B : Mat m F} (d : critical A B) (a : low p A) (w : low q B) :
      side 0 (part q B) := by
    have e := lead_bal (balance_critical d) (((a.mono v.le).sub w).tr.mul w)
    rw [part_mul ((a.mono v.le).sub w).tr w,part_transpose,part_sub,low_iff.mp a _ v] at e
    have j := congrArg (part (q+q)) (show Bᵀ*std m F*B = std m F from d.1)
    rw [part_mul (w.tr.right jlow) w,right_part w.tr jlow,jpart,part_transpose,
      low_iff.mp jlow _ (add_neg t t)] at j
    rw [central_side_eq]
    exact ⟨j,(bal_skew _).mpr e⟩
  exact ⟨h c b l,by rw [transpose_zero,← part_transpose]; exact h (transpose_branch c) b.tr l.tr⟩

theorem first_zero (c : critical U X) (b : low p U) (l : low q X) (v : q<p) (t : q<0) :
    pairing (part q X) (part p U)=0 :=
  perpendicular (first_central c b l v t) (first_orth c b l)
    (by rw [← part_transpose,← part_transpose]; exact first_orth (transpose_branch c) b.tr l.tr)

theorem first_pair (b : low p U) (l : low q X) :
    (pairing U X).coeff (p+q) = pairing (part p U) (part q X) := by
  rw [pairing,pairing,← part_transpose,← part_mul b.tr l]
  simp only [trace,diag_apply,HahnSeries.coeff_sum]
  rfl

theorem first_diff (d : Derivation ℚ ℂ ℂ) (p : ℚ) (X : Mat m F) :
    part p (md (differentiate 0 d) X)=md d (part p X) := by
  ext i j
  simp [part,md,coeff_diff]

theorem reciprocity_first (c : critical U X) (b : low p U) (l : low q X)
    (d : Derivation ℚ ℂ ℂ) :
    (q:ℂ)*pairing (part q X) (md d (part p U)) =
      (p:ℂ)*pairing (part p U) (md d (part q X)) := by
  obtain ⟨f⟩ := complex_model
  have h := (transport f _ _).mp c
  have g := congrArg (fun x : F => x.coeff (q+p)) (critical_symmetry h
    (differentiate 1 0) (differentiate 0 d))
  rw [first_pair (low_diff _ _ l) (low_diff _ _ b),add_comm q p,
    first_pair (low_diff _ _ b) (low_diff _ _ l),euler_part,euler_part,first_diff,first_diff] at g
  simpa only [pairing,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul] using g

theorem exponent_balance (c : critical U X) (b : low p U) (l : low q X)
    (v : q<p) (t : q<0) (d : Derivation ℚ ℂ ℂ) :
    ((q+p:ℚ):ℂ)*pairing (part q X) (md d (part p U))=0 := by
  have e := congrArg d (first_zero c b l v t)
  rw [md_pairing,pairing_swap (md d (part q X)),map_zero] at e
  rw [Rat.cast_add]
  linear_combination reciprocity_first c b l d + (p:ℂ)*e


theorem exact_pole (c : critical U X) (b : low p U) (l : low q X)
    (v : q<p) (t : q<0) (z : part q X≠0)
    (a : AlgebraicIndependent ℚ (flat (part p U))) : q= -p := by
  by_contra e
  have h : ((q+p:ℚ):ℂ)≠0 := by exact_mod_cast mt (fun g => eq_neg_of_add_eq_zero_left g) e
  apply z
  ext i j
  obtain ⟨d,s⟩ := independent_free a (flat (Matrix.single i j 1))
  have w : md d (part p U)=Matrix.single i j 1 := Matrix.ext fun k l => s (k,l)
  have g := (mul_eq_zero.mp (exponent_balance c b l v t d)).resolve_left h
  rwa [w,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at g

theorem order_floor (c : critical U X) (b : low p U)
    (a : AlgebraicIndependent ℚ (flat (part p U))) : low (-|p|) X := by
  by_cases z : X=0
  · rw [z]; exact fun _ _ _ _ => rfl
  obtain ⟨q,l,h⟩ := leading z
  refine l.mono (le_of_not_gt fun k => ?_)
  have i := exact_pole c b l (k.trans_le (neg_abs_le _)) (k.trans_le (neg_nonpos.mpr (abs_nonneg _))) h a
  exact (i ▸ k : -p < -|p|).not_ge (neg_le_neg (le_abs_self _))

theorem shrinking_dichotomy (c : critical U X) (b : low p U) (v : 0<p)
    (a : AlgebraicIndependent ℚ (flat (part p U))) :
    low 0 X ∨ (low (-p) X ∧ part (-p) X≠0 ∧ central 0 (part (-p) X) ∧
      pairing (part (-p) X) (part p U)=0) := by
  by_cases e : low 0 X
  · exact Or.inl e
  have z : X≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,h⟩ := leading z
  have t : q<0 := lt_of_not_ge (fun k => e (l.mono k))
  have w := t.trans v
  rw [← exact_pole c b l w t h a]
  exact Or.inr ⟨l,h,first_central c b l w t, first_zero c b l w t⟩

end SP03.Series.Ray
end
