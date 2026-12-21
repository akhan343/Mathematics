module
public import SP03.SmallFixed

/-! Evenness separately at each pole rank and at each finite level. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Ray
variable {m : ℕ} {U V : ComplexMat m}

theorem paired {α : Type} [Finite α] (j : α → α) (i : Function.Involutive j)
    (n : ∀ a, j a≠a) : Even (Nat.card α) := by
  let := Fintype.ofFinite α
  let e := Fintype.equivFin α
  rw [Nat.card_eq_fintype_card]
  apply even_involution (fun k => e (j (e.symm k)))
  · intro k
    simp only [e.symm_apply_apply,i _,e.apply_symm_apply]
  intro k w
  exact n (e.symm k) (e.injective (w.trans (e.apply_symm_apply k).symm))

theorem strata_even (a : AlgebraicIndependent ℚ (flat U)) (hm : 0<m) (i : ℕ) :
    Even (strata U i) := by
  let A := {x : Limits U // score x.val=level m i}
  have k (Z : ComplexMat m) : middle (-Z)=middle Z := by
    rw [middle,middle,adj_neg,rot_neg,neg_mul,mul_neg,neg_neg]
  have c {Z : ComplexMat m} (z : Stationary U Z) : Stationary U (-Z) := by
    have b : bracket (-Z) U= -bracket Z U := by
      rw [bracket,bracket,adj_neg,neg_mul,mul_neg]; abel
    refine ⟨?_,?_,?_,?_⟩
    · rw [sharp_sp,adj_neg,neg_mul,mul_neg,neg_neg,sharp_sp.mp z.sp]
    · rw [base_middle,k,← base_middle,z.zero]
    · rw [b,even,rot_neg,← neg_add,← even,z.left,neg_zero]
    rw [b,wall_middle,k,← wall_middle,show odd (-bracket Z U) = -odd (bracket Z U) by
      rw [odd,odd,rot_neg]; abel,cm_neg,z.right,neg_zero]
  let j : A → A := fun x => ⟨⟨-x.val.val,c x.val.property⟩,by
    change score (-x.val.val)=_
    rw [score_trace,k,← score_trace,x.property]⟩
  let := finite_limits a
  apply paired j
  · intro x; exact Subtype.ext (Subtype.ext (neg_neg _))
  intro x b
  have g : -x.val.val=x.val.val := congrArg (fun z => z.val.val) b
  have f : x.val.val=0 := double_zero (eq_neg_iff_add_eq_zero.mp g.symm)
  have t := sharp_sp.mp x.val.property.sp
  rw [f,Matrix.mul_zero] at t
  let w : Idx m := .inl ⟨0,hm⟩
  exact zero_ne_one (by simpa using congrArg (fun A => A w w) t : (0:ℂ)=1)

def bar : ℂ ≃+* ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv z := by simp
  right_inv z := by simp
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _

def reflectSeries (X : Mat m F) := flipJ ((extend_coeff bar).mapMatrix X)

theorem reflected_part (q : ℚ) (X : Mat m F) :
    part q (reflectSeries X)=twist (part q X) := by
  rw [reflectSeries,part_flip_all,at_part]
  rfl

theorem reflected_twice (X : Mat m F) : reflectSeries (reflectSeries X)=X := by
  apply part_ext
  intro q
  rw [reflected_part,reflected_part,twist_twice]

theorem flip_crit {K : Type} [Field K] [CharZero K] {X A : Mat m K} {t : K}
    (c : critical (t • A) X) : critical (t • flipJ A) (flipJ X) := by
  have g := c
  conv at g => arg 2; rw [← flip_flip X]
  have h := congrArg rot (raw_iff.mp g).2
  have f : rot (flipJ X) = -X := by rw [rot,flip_flip]
  rw [raw,base,rot_add,rot_smul,rot_bracket,rot_bracket,f,rot_neg,rot_zero] at h
  have b (Y : Mat m K) : bracket (-X) (-Y)=bracket X Y := by
    rw [bracket,adj_neg,adj_neg,neg_mul,neg_mul,mul_neg,mul_neg,neg_neg,neg_neg,bracket]
  rw [b,show rot A= -flipJ A from rfl,b] at h
  exact raw_iff.mpr ⟨c.1,h⟩

theorem reflected_crit {X : Mat m F} (c : critical (scale (datum U)) X) :
    critical (scale (datum (twist U))) (reflectSeries X) := by
  have k := (transport (extend_coeff bar) _ _).mp c
  rw [along_scale] at k
  change critical (scale (datum (flipJ (bar.mapMatrix U)))) _
  rw [data_flip]
  exact flip_crit k

theorem pole_spec (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U) :
    central 0 (part (-1) x.val.val) ∧ part (-1) x.val.val ≠ 0 := by
  have k : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
  have i := (shrinking_dichotomy x.val.property k (by norm_num)
    (by rwa [scale,shrinking_data,part_mono])).resolve_left x.property
  exact ⟨i.2.2.1,i.2.1⟩

theorem even_at_fixed (a : AlgebraicIndependent ℚ (flat U)) (t : twist U=U) (r : ℕ) :
    Even (poles U r) := by
  let A := {x : Escaping U // (part (-1) x.val.val).rank=r}
  have c (x : Escaping U) : critical (scale (datum U)) (reflectSeries x.val.val) := by
    have b := reflected_crit x.val.property
    rwa [t] at b
  have g (x : Escaping U) : ¬low 0 (reflectSeries x.val.val) := by
    intro h
    have j := low_iff.mp h (-1) (by norm_num)
    rw [reflected_part] at j
    have z := congrArg twist j
    rw [twist_twice,show twist (0 : ComplexMat m)=0 by simp [twist]] at z
    exact (pole_spec a x).2 z
  let j : A → A := fun x => ⟨⟨⟨reflectSeries x.val.val.val,c x.val⟩,g x.val⟩,by
    change (part (-1) (reflectSeries x.val.val.val)).rank = r
    rw [reflected_part,(central_twist (pole_spec a x.val).1).2,x.property]⟩
  let := finite_escape a
  apply paired j
  · intro x
    exact Subtype.ext (Subtype.ext (Subtype.ext (reflected_twice _)))
  intro x h
  have e : reflectSeries x.val.val.val = x.val.val.val :=
    congrArg (fun z => z.val.val.val) h
  have k := congrArg (part (-1)) e
  rw [reflected_part] at k
  exact (pole_spec a x.val).2 (central_fixed (pole_spec a x.val).1 k)

theorem poles_even (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) : Even (poles U r) := by
  obtain ⟨V,t,b⟩ := independent_fixed a
  rw [pole_independent a b]
  exact even_at_fixed b t r

end SP03.Series.Small
end
