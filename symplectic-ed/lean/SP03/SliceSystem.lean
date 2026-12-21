module
public import SP03.SliceMove

/-! Polynomial presentation and simplicity on the normalized open set. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

open MvPolynomial TrivSqZeroExt
variable {R' : Type} [CommRing R']

abbrev Full (m r : ℕ) := Param r ⊕ Row m r
def par (x : Full m r → R) := x ∘ Sum.inl
def vec (x : Full m r → R) := x ∘ Sum.inr

def system (J V : Mat m R) (x : Full m r → R) : Full m r → R :=
  Sum.elim (quad J (vec x) 1) (op J V (par x) *ᵥ vec x)

theorem op_map (f : R →+* R') (J V : Mat m R) (p : Param r → R) :
    (op J V p).map f=op (J.map f) (V.map f) (f ∘ p) := by
  have a (b) : (alt p b).map f=alt (f ∘ p) b := by
    ext i j
    simp [alt,apply_ite f]
  have l : (diagonal (diagP p)).map f=diagonal (diagP (f ∘ p)) := by
    ext i j
    simp [diagP,diagonal_apply,apply_ite f]
  rw [op,map_operator,l,a,a,Matrix.map_zero f (map_zero f),
    Matrix.map_one f (map_zero f) (map_one f)]
  rfl

theorem quad_map (f : R →+* R') (J : Mat m R) (v : Row m r → R) (s : R) (i : Param r) :
    f (quad J v s i) = quad (J.map f) (f ∘ v) (f s) i := by
  have e {ι κ : Type} (M : Matrix ι κ R) (i j) : f (M i j) = M.map f i j := rfl
  have u : (fstM v).map f = fstM (f ∘ v) := rfl
  have w : (sndM v).map f = sndM (f ∘ v) := rfl
  simp only [quad,apply_ite f,map_sub,map_pow,e,Matrix.map_mul,Matrix.transpose_map,u,w]

theorem sys_map (f : R →+* R') (J V : Mat m R) (x : Full m r → R) (i : Full m r) :
    f (system J V x i) = system (J.map f) (V.map f) (f ∘ x) i := by
  cases i with
  | inl i => rw [system,Sum.elim_inl,quad_map,map_one]; rfl
  | inr i => rw [system,Sum.elim_inr,RingHom.map_mulVec,op_map]; rfl

def rows (r : ℕ) (U : ComplexMat m) : Full m r → Pol (Full m r) :=
  system ((std m ℂ).map C) (U.map C) X

theorem rows_eval (f : ℂ →+* R) (U : ComplexMat m) (x : Full m r → R) (i : Full m r) :
    eval₂Hom f x (rows r U i) = system ((std m ℂ).map f) (U.map f) x i := by
  have b (M : ComplexMat m) : (M.map C).map (eval₂Hom f x)=M.map f :=
    Matrix.ext fun _ _ => eval₂Hom_C _ _ _
  rw [rows,sys_map,b,b,show eval₂Hom f x ∘ X=x from funext fun _ => eval₂Hom_X' _ _ _]

theorem rows_apply (U : ComplexMat m) (x : Full m r → ℂ) :
    polys (rows r U) x = system (std m ℂ) U x := by
  funext i
  exact rows_eval (RingHom.id ℂ) U x i

theorem sys_iff {J V : Mat m R} {a : R} (h : a*2=1) (j : Jᵀ = -J)
    (x : Full m r → R) (k : IsUnit (diagonal (diagP (par x))).det)
    (s : Separate (diagP (par x))) :
    system J V x = 0 ↔
      Solution J V (fstM (vec x)) (sndM (vec x)) (alt (par x) false)
        (alt (par x) true) (diagP (par x)) := by
  rw [solution_iff h j k s,Gauge.split]
  exact ⟨fun e => ⟨funext fun i => congrFun e (.inl i),funext fun i => congrFun e (.inr i)⟩,
    fun ⟨b,c⟩ => funext fun i => by cases i <;> simp [system,b,c]⟩

def Good (U : ComplexMat m) (x : Full m r → ℂ) :=
  Solution (std m ℂ) U (fstM (vec x)) (sndM (vec x)) (alt (par x) false)
    (alt (par x) true) (diagP (par x))

theorem Good.zero {x : Full m r → ℂ} (g : Good U x) : polys (rows r U) x = 0 := by
  rw [rows_apply]
  exact (sys_iff (a:=(2:ℂ)⁻¹) (by norm_num) std_transpose x g.reg g.sep).mpr g

theorem Good.rigid {x : Full m r → ℂ} (g : Good U x)
    (a : AlgebraicIndependent ℚ (flat U)) : Rigid (rows r U) x := by
  intro z t
  let w := jet x z
  have e : system ((std m ℂ).map liftC) (U.map liftC) w = 0 := by
    funext i
    rw [← rows_eval,t,g.zero,Pi.zero_apply,map_zero,Pi.zero_apply]
  have k : IsUnit (diagonal (diagP (par w))).det := by
    let f := (fstHom ℂ ℂ ℂ).toRingHom
    have p : (diagonal (diagP (par w))).map f = diagonal (diagP (par x)) := by
      ext i j
      simp only [Matrix.map_apply,diagonal_apply,apply_ite f,map_zero]
      rfl
    rw [isUnit_iff_isUnit_fst]
    change IsUnit (f _)
    rw [RingHom.map_det, RingHom.mapMatrix_apply,p]
    exact g.reg
  have s : Separate (diagP (par w)) := by
    intro i j u
    rw [isUnit_iff_isUnit_fst,fst_sub]
    exact g.sep i j u
  obtain ⟨b,c,d,l,u⟩ := rigid_all a ((sys_iff half skew_J w k s).mp e)
  have vanish {ι κ : Type} {M : Matrix ι κ Jet} (p : diff eps M=0) (i j) :
      (M i j).snd = 0 := congrArg (fun N => (N i j).snd) p
  funext i
  rcases i with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · rcases lt_trichotomy i j with q|q|q
    · have y := vanish l i j
      simp only [alt,of_apply,q,ite_true,Bool.false_eq_true,ite_false] at y
      exact y
    · subst j
      have y := vanish d i i
      rw [diagonal_apply_eq] at y
      exact y
    · have y := vanish u j i
      simp only [alt,of_apply,q,ite_true] at y
      exact y
  · exact vanish b i j
  · exact vanish c i j

end SP03.Series.Gauge.Slice
end
