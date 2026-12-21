module
public import SP03.SmallRigidity

/-! The amplitude is encoded in a forced complex jet. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Ray
variable {m : ℕ} {U Z : ComplexMat m} {X Y : Mat m F} {k l : F}
  {c d e : ℂ} {i j : Idx m}

theorem forced_jet (a : Rigid U Z i j) (p : X i j=1) (z : Z i j=1)
    (r : Branch U X k) (x : initial 0 X Z) (b : At 0 k c) (n : c≠0) :
    ∃ H : ComplexMat m, H i j=0 ∧ Tangent U Z H c 1 := by
  have h : X i j=datum Z i j := by simp [p,datum,z]
  have y := step_jet a h r (constant_branch (cone_point r x b)) x
    (initial.const Z) b (At.zero 0) (b.nz n)
  rwa [add_zero] at y

theorem chart_unique (a : Rigid U Z i j) (p : X i j=1) (v : Y i j=1) (z : Z i j=1)
    (r : Branch U X k) (s : Branch U Y l) (x : initial 0 X Z) (y : initial 0 Y Z)
    (b : At 0 k c) (t : At 0 l d) (n : c≠0) (o : d≠0) : k=l ∧ X=Y := by
  have h := p.trans v.symm
  have w : k=l := by
    by_contra bad
    obtain ⟨H,m,u⟩ := forced_jet a p z r x b n
    obtain ⟨G,f,g⟩ := step_jet a h r s x y b t bad
    exact o (add_left_cancel ((a.unique g u f m).trans (add_zero _).symm))
  refine ⟨w,?_⟩
  apply sub_eq_zero.mp
  apply part_ext
  intro q
  rw [part_zero]
  apply low_iff.mp (step_bound (q:=q+1) a h r s x y b t ?_) q (by linarith)
  rw [w,sub_self,mul_zero]
  exact (At.zero _).lo

def headPole {U : ComplexMat m} (x : Escaping U) :=
  flipJ (part (-1) x.val.val)

theorem leading_pole (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U) :
    initial 0 (scale (flipJ x.val.val)) (headPole x) := by
  have k : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
  have w := (shrinking_dichotomy x.val.property k (by norm_num)
    (by rwa [scale,shrinking_data,part_mono])).resolve_left x.property
  have u := At.par.action (show initial (-1) (flipJ x.val.val) (headPole x) from
    ⟨w.1.flip,part_flip_all _ _⟩)
  rw [show (1:ℚ)+ -1=0 by norm_num,one_smul] at u
  exact u

theorem in_chart (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U)
    (h : headPole x=c • Z) (z : Z i j=1) (n : c≠0) :
    ∃ k : F, At 0 k c⁻¹ ∧
      let A := k • scale (flipJ x.val.val)
      A i j=1 ∧ initial 0 A Z ∧ Branch U A k := by
  have g := leading_pole a x
  rw [h] at g
  let M := scale (flipJ x.val.val)
  have b : At 0 (M i j) c := by
    refine ⟨g.1 i j,?_⟩
    have e := congrArg (fun T => T i j) g.2
    rw [Matrix.smul_apply,z,smul_eq_mul,mul_one] at e
    exact e
  have b' := b.inverse n
  have v := b'.left g
  rw [inv_smul_smul₀ n] at v
  refine ⟨_,b',?_,v,to_branch ?_ _⟩
  · change ((M i j)⁻¹ • M) i j=1
    rw [Matrix.smul_apply,smul_eq_mul,inv_mul_cancel₀ (b.nz n)]
  rw [flip_flip]
  exact x.val.property

theorem pole_jet (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U)
    (r : Rigid U Z i j) (z : Z i j=1) (h : headPole x=c • Z) (n : c≠0) :
    Both U Z 0 0 ∧ ∃ H : ComplexMat m, H i j=0 ∧ Tangent U Z H c⁻¹ 1 := by
  obtain ⟨_,b,p,t,s⟩ := in_chart a x h z n
  exact ⟨cone_point s t b,forced_jet r p z s t b (inv_ne_zero n)⟩

theorem one_per_line (a : AlgebraicIndependent ℚ (flat U)) (x y : Escaping U)
    (r : Rigid U Z i j) (z : Z i j=1)
    (h : headPole x=c • Z) (n : c≠0) (g : headPole y=d • Z) (o : d≠0) : x=y := by
  obtain ⟨k,b,p,t,s⟩ := in_chart a x h z n
  obtain ⟨l,b',p',t',s'⟩ := in_chart a y g z o
  obtain ⟨eq,u⟩ := chart_unique r p p' z s s' t t' b b' (inv_ne_zero n) (inv_ne_zero o)
  rw [← eq] at u
  have cancel {t : F} (n : t≠0) {A B : Mat m F} (h : t • A=t • B) : A=B := by
    ext i j : 1
    exact mul_left_cancel₀ n (show t * A i j=t * B i j from congrArg (fun R => R i j) h)
  have w := cancel (b.nz (inv_ne_zero n)) u
  have q := cancel nonzero (A:=flipJ x.val.val) (B:=flipJ y.val.val) w
  apply Subtype.ext
  apply Subtype.ext
  simpa only [flip_flip] using congrArg flipJ q

end SP03.Series.Small
end
