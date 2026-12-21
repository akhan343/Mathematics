module
public import SP03.TriangleFullCount

/-! Transporting the eight two-colour supports to the symmetric one. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable (a b t : B)
def phase (t : B) : ℂ := if t=0 then 1 else Complex.I
def flip : D := Sum.elim (fun i => phase t * pm ℂ (base a b i))
  (fun i => phase t * pm ℂ (base a b i+t))

theorem flip_ix (e h) : flip a b t (ix e h)=phase t*pm ℂ (base a b e+h*t) := by
  rcases bits h with rfl|rfl <;> simp [ix,flip]

theorem phase_sq : phase t*phase t=pm ℂ t := by
  rcases bits t with rfl|rfl <;> simp [phase]

theorem flip_sq (i : I) : flip a b t i*flip a b t i=pm ℂ t := by
  obtain ⟨e,h,rfl⟩ := cover i
  rw [flip_ix,mul_mul_mul_comm,phase_sq,show ∀ h, pm ℂ h*pm ℂ h=1 from Census.sign_square,mul_one]

theorem flip_ne (i : I) : flip a b t i ≠ 0 := by
  intro e; have q := flip_sq a b t i
  unfold pm at q; split at q <;> simp [e] at q

theorem flip_swap (i : I) : flip a b t i*flip a b t i.swap=1 := by
  obtain ⟨e,h,rfl⟩ := cover i
  have q : base a b e+(h+1)*t=base a b e+h*t+t := by ring
  rw [sw,flip_ix,flip_ix,mul_mul_mul_comm,phase_sq,q]
  generalize base a b e+h*t=u
  rcases bits t with rfl|rfl <;> rcases bits u with rfl|rfl <;> simp [bb]

theorem flip_edge (e h) :
    flip a b t (ix (r e) h) = flip a b t (ix (l e) 0)*pm ℂ (base a b e+h*t) := by
  have q : ∀ a b e : B, a+(a+b+e)=b+e := by decide
  have w : ∀ a b e, base a b e = base a b (l e)+base a b (r e) := by decide
  rw [flip_ix,flip_ix,zero_mul,add_zero,mul_assoc,
    show ∀ u v, pm ℂ u * pm ℂ v=pm ℂ (u+v) from fun u v => (Census.sign_add u v).symm,
    w a b e,q]

def turn (X : ComplexMat 3) := diagonal (flip a b t)*X
def twisted (d : D) (i : I) := flip a b t i*d i

theorem turn_critical {d : D} {X} (h : critical (diagonal d) X) :
    critical (diagonal (twisted a b t d)) (turn a b t X) := by
  let S := diagonal (flip a b t)
  have u : S * std 3 ℂ * S = std 3 ℂ := by
    ext i j
    have v := flip_swap a b t i
    rcases i with i|i <;> rcases j with j|j <;>
      simp [S,std_blocks,Matrix.one_apply] <;> split <;> subst_vars <;> simp_all
  have v : S*S=(pm ℂ t) • (1:ComplexMat 3) := by
    unfold S; rw [diagonal_mul_diagonal]; ext i j
    simp [flip_sq,Matrix.diagonal_apply,Matrix.one_apply]
  have y : diagonal (twisted a b t d)=S*diagonal d := (diagonal_mul_diagonal _ _).symm
  rw [y]
  change critical (S*diagonal d) (S*X)
  constructor
  · rw [Sp,transpose_mul,show Sᵀ=S from diagonal_transpose _,Matrix.mul_assoc Xᵀ,
      Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc _ S X,u,← Matrix.mul_assoc]
    exact h.1
  · intro H z
    rw [pairing,← Matrix.mul_sub,transpose_mul,show Sᵀ=S from diagonal_transpose _,
      Matrix.mul_assoc S X,Matrix.mul_assoc,← Matrix.mul_assoc S S,v,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,trace_smul]
    exact (congrArg ((pm ℂ t) • ·) (h.2 H z)).trans (smul_zero _)

theorem twist_ind {d : D} (k : AlgebraicIndependent ℚ d) :
    AlgebraicIndependent ℚ (twisted a b t d) := by
  apply Matching.dense_data k
  intro δ w i
  have n := flip_ne a b t i
  have z : δ (pm ℂ t)=0 := by unfold pm; split <;> simp
  rw [← flip_sq a b t i,Derivation.leibniz,smul_eq_mul,add_self_eq_zero] at z
  have g := (mul_eq_zero.mp z).resolve_left n
  specialize w i
  rw [twisted,Derivation.leibniz,g,smul_zero,add_zero,smul_eq_mul] at w
  exact (mul_eq_zero.mp w).resolve_left n

def move (f : ℂ ≃+* ℂ) (X : ComplexMat 3) := f.mapMatrix (turn a b t X)
theorem move_apply (f : ℂ ≃+* ℂ) (X : ComplexMat 3) (i j) :
    move a b t f X i j=f (flip a b t i * X i j) := by
  rw [move,turn,RingEquiv.mapMatrix_apply,Matrix.map_apply,diagonal_mul]

theorem move_inj (f : ℂ ≃+* ℂ) : Function.Injective (move a b t f) := by
  intro X Y e
  ext i j
  have h := congrArg (fun W : ComplexMat 3 => W i j) e
  simp only [move_apply,f.injective.eq_iff] at h
  exact mul_left_cancel₀ (flip_ne a b t i) h

theorem move_free (f : ℂ ≃+* ℂ) {X} (h : Census.free X) :
    Census.free (move a b t f X) := by
  intro g q
  apply h g
  apply move_inj a b t f
  refine Eq.trans ?_ q
  ext i j
  have z (k) : f (Census.signs g k)=Census.signs g k := by
    simp only [Census.signs,Function.comp_apply,Census.sign]; split <;> simp
  rw [Census.turn_apply,move_apply,move_apply,Census.turn_apply,map_mul,map_mul,map_mul,z,z,map_mul]
  ring

theorem coord_ne {d : D} (k : AlgebraicIndependent ℚ d) (X : ComplexMat 3) (e c) :
    coord d X e c ≠ 0 ↔ X (ix (l e) 0) (ix (r e) c.1) +
      pm ℂ c.2*X (ix (r e) c.1) (ix (l e) 0) ≠ 0 := by
  rw [coord,div_ne_zero_iff,and_iff_left (mul_ne_zero two_ne_zero (coeff_ne k _ _))]

theorem symmetric_pattern {d : D} (k : AlgebraicIndependent ℚ d) {X}
    (h : double (coord d X) a b t) (f : ℂ ≃+* ℂ) :
    double (coord d (move a b t f X)) 0 0 0 := by
  rintro e ⟨i,j⟩
  let u := base a b e+i*t
  have q : j+u=u ↔ j=0 := by simp
  have v := h e (i,j+u)
  rw [coord_ne k] at v
  have w : (i,j+u)=colors a b t e (i,j+u).1 ↔ j=0 := by simp [colors]; exact q
  have z : (i,j)=colors 0 0 0 e (i,j).1 ↔ j=0 := by fin_cases e <;> simp [colors,base]
  rw [coord_ne k,z,← w,← v,move_apply,move_apply,flip_edge]
  have m : f (pm ℂ j)=pm ℂ j := by unfold pm; split <;> simp
  simp only
  rw [← m,← map_mul,← map_add,map_ne_zero_iff f f.injective,
    show pm ℂ (j+u)=pm ℂ j*pm ℂ (base a b e+i*t) from Census.sign_add _ _]
  rw [show ∀ v w z p : ℂ, v*w+z*(v*pm ℂ (base a b e+i*t)*p)=
      v*(w+z*pm ℂ (base a b e+i*t)*p) by intros; ring,mul_ne_zero_iff,
    and_iff_right (flip_ne _ _ _ _)]

theorem compare (s : Place) :
    Nat.card (Part s (fun x => double x a b t)) ≤ Nat.card (Part s (fun x => double x 0 0 0)) := by
  let := Census.finite_diag (by decide) s.indep
  obtain ⟨f,w⟩ := Series.conjugate (twist_ind a b t s.indep) s.indep
  have p : f.mapMatrix (diagonal (twisted a b t s.d))=diagonal s.d := by
    ext i j
    change f (diagonal _ i j)=_
    by_cases e : i=j
    · subst j; rw [diagonal_apply_eq,diagonal_apply_eq,w]
    · rw [diagonal_apply_ne _ e,diagonal_apply_ne _ e,map_zero]
  have z {X} (h : critical (diagonal s.d) X) : critical (diagonal s.d) (move a b t f X) := by
    have q := (Series.transport f _ _).mp (turn_critical a b t h)
    rw [p] at q; exact q
  let F (x : Part s (fun x => double x a b t)) : Part s (fun x => double x 0 0 0) :=
    ⟨⟨⟨_,z x.val.val.property⟩,move_free a b t f x.val.property⟩,
      symmetric_pattern a b t s.indep x.property f⟩
  apply Nat.card_le_card_of_injective F
  intro i j h
  exact Subtype.ext (Subtype.ext (Subtype.ext (move_inj a b t f
    (congrArg (fun x : Part s (fun x => double x 0 0 0) => x.val.val.val) h))))

end SP03.Triple.Triangle
