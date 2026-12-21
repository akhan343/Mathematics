module
public import SP03.PencilOpen

/-! A nonempty principal Zariski open admitting a symplectic splitting.
Only the transverse linear problem uses this change of basis. -/
@[expose] public section
noncomputable section
namespace SP03.Pencil
open Matrix MvPolynomial Filter Topology
variable {m : ℕ}

theorem remove_slack {A B : ComplexMat m} (a : skew A) (b : A + symPart B = 0) :
    A = 0 := by
  have t := congrArg Matrix.transpose b
  rw [transpose_add,show Aᵀ = _ from a,symPart,transpose_add,transpose_transpose,transpose_zero,
    add_comm Bᵀ] at t
  have nr : A = -A := add_right_cancel (b.trans t.symm)
  ext i j
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congrArg (fun M => M i j) nr))

def Split (U : ComplexMat m) :=
  ∃ (R : ComplexMat m) (d : Fin m → ℂ), good d ∧ Sp R ∧ gram (U*R) = jd d

theorem split_near {d : Fin m → ℂ} (h : good d) :
    ∀ᶠ u in 𝓝 (flat (refMat d)), Split (matrixOf u) := by
  filter_upwards [solve_near h] with u hu
  obtain ⟨x,g,e⟩ := hu
  refine ⟨matrixOf x.1,x.2.2.2,g,?_,?_⟩
  · apply sub_eq_zero.mp
    apply remove_slack (B:=matrixOf x.2.1)
    · simp [skew,Matrix.mul_assoc]; abel
    exact congrArg (fun v => matrixOf v.1) e
  · apply sub_eq_zero.mp
    apply remove_slack (B:=matrixOf x.2.2.1)
    · simp [skew,gram,Matrix.mul_assoc]; abel
    exact congrArg (fun v => matrixOf v.2) e

abbrev Extra (m : ℕ) := Entry m ⊕ Fin m ⊕ Fin m ⊕ Fin m × Fin m
abbrev Poly (m : ℕ) := MvPolynomial (Entry m ⊕ Extra m) ℂ
def dvar (i : Fin m) : Poly m := X (.inr (.inr (.inl i)))
def rvar (m : ℕ) : Mat m (Poly m) := of fun i j => X (.inr (.inl (i,j)))
def uvar (m : ℕ) : Mat m (Poly m) := of fun i j => X (.inl (i,j))
def jvar (m : ℕ) : Mat m (Poly m) := (std m ℂ).map C
def gvar (A : Mat m (Poly m)) := Aᵀ * jvar m * A
def cert (m : ℕ) : Set (Poly m) :=
  {p | (∃ i j, p = (gvar (rvar m) - jvar m) i j) ∨
       (∃ i j, p = (gvar (uvar m * rvar m) -
         jvar m * diagonal (fun i : Idx m => dvar (halfIdx i))) i j) ∨
       (∃ i, p = dvar i * X (.inr (.inr (.inr (.inl i)))) - 1) ∨
       (∃ i j, i ≠ j ∧ p = (dvar i - dvar j) * X (.inr (.inr (.inr (.inr (i,j))))) - 1)}

def spec (u : Coords m) (x : Extra m → ℂ) := eval (Sum.elim u x)
def dx (x : Extra m → ℂ) (i : Fin m) := x (.inr (.inl i))
def rx (x : Extra m → ℂ) : ComplexMat m := matrixOf (fun i => x (.inl i))

theorem eval_cert (u : Coords m) (x : Extra m → ℂ) :
    (∀ p ∈ cert m, spec u x p = 0) ↔
    Sp (rx x) ∧ gram (matrixOf u * rx x) = jd (dx x) ∧
    (∀ i, dx x i * x (.inr (.inr (.inl i))) = 1) ∧
    (∀ i j, i ≠ j → (dx x i - dx x j) * x (.inr (.inr (.inr (i,j)))) = 1) := by
  let a := spec u x
  have ej : a.mapMatrix (jvar m) = std m ℂ := by ext i j; simp [a,spec,jvar]
  have er : a.mapMatrix (rvar m) = rx x := by ext i j; simp [a,spec,rvar,rx,matrixOf]
  have eu : a.mapMatrix (uvar m) = matrixOf u := by ext i j; simp [a,spec,uvar,matrixOf]
  have eg (A : Mat m (Poly m)) : a.mapMatrix (gvar A) = gram (a.mapMatrix A) := by
    rw [gvar,map_mul,map_mul,ej]; rfl
  have ed : a.mapMatrix (diagonal fun i => dvar (halfIdx i)) = paired (dx x) := by
    rw [paired_diag]; ext i j
    by_cases e : i=j <;> simp [a,spec,e,dvar,dx]
  have one : a.mapMatrix (gvar (rvar m) - jvar m) = gram (rx x) - std m ℂ := by
    rw [map_sub,eg,er,ej]
  have two : a.mapMatrix (gvar (uvar m * rvar m) - jvar m * diagonal (fun i => dvar (halfIdx i))) =
      gram (matrixOf u * rx x) - jd (dx x) := by rw [map_sub,eg,map_mul,eu,er,map_mul,ej,ed,jd]
  change _ ↔ gram (rx x) = std m ℂ ∧ _
  rw [← sub_eq_zero,← one,← sub_eq_zero (a:=gram _),← two]
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j => h _ (.inl ⟨i,j,rfl⟩),
      Matrix.ext fun i j => h _ (.inr (.inl ⟨i,j,rfl⟩)),?_,?_⟩
    · intro i; simpa [spec,dvar,dx,sub_eq_zero] using h _ (.inr (.inr (.inl ⟨i,rfl⟩)))
    · intro i j ne
      simpa [spec,dvar,dx,sub_eq_zero] using h _ (.inr (.inr (.inr ⟨i,j,ne,rfl⟩)))
  · rintro ⟨f,g,h,k⟩ p (⟨i,j,rfl⟩|⟨i,j,rfl⟩|⟨i,rfl⟩|⟨i,j,ne,rfl⟩)
    · exact congrArg (fun M : ComplexMat m => M i j) f
    · exact congrArg (fun M : ComplexMat m => M i j) g
    · simpa [spec,dvar,dx,sub_eq_zero] using h i
    · simpa [spec,dvar,dx,sub_eq_zero] using k i j ne
theorem exists_cert (u : Coords m) :
    Split (matrixOf u) ↔ ∃ x : Extra m → ℂ, ∀ p ∈ cert m, eval (Sum.elim u x) p = 0 := by
  constructor
  · rintro ⟨R,d,⟨i,n⟩,s,g⟩
    let x : Extra m → ℂ := Sum.elim (flat R) (Sum.elim d
      (Sum.elim (fun j => (d j)⁻¹) (fun j => (d j.1-d j.2)⁻¹)))
    exact ⟨x,(eval_cert u x).mpr ⟨s,g,fun j => mul_inv_cancel₀ (n j),
      fun j k h => mul_inv_cancel₀ (sub_ne_zero.mpr (i.ne h))⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨s,g,n,i⟩ := (eval_cert u x).mp h
    refine ⟨_,_,⟨?_,fun j => left_ne_zero_of_mul ((n j).trans_ne one_ne_zero)⟩,s,g⟩
    intro j k e
    by_contra ne
    have r := i _ _ ne
    rw [e,sub_self,zero_mul] at r
    exact zero_ne_one r

theorem open_hits {P S : Coords m → Prop} {u : Coords m}
    (hp : OnOpen P) (near : ∀ᶠ v in 𝓝 u, S v) : ∃ v, P v ∧ S v := by
  obtain ⟨f,n,hf⟩ := hp
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp near
  let s := fun i => Metric.ball (u i) r
  have large : ∀ i, (s i).Infinite := fun i =>
    infinite_of_mem_nhds (u i) (Metric.ball_mem_nhds _ hr)
  by_contra hno
  apply n
  apply MvPolynomial.funext_set s large
  intro x hx
  rw [map_zero]
  by_contra neq
  exact hno ⟨x,hf _ neq,hh ((dist_pi_lt_iff hr).mpr fun i => hx i trivial)⟩

theorem generic_split (m : ℕ) : OnOpen fun u : Coords m => Split (matrixOf u) := by
  let d (i : Fin m) : ℂ := ((i.val+1 : ℕ) : ℂ)
  have ok : good d := by
    constructor
    · intro i j e
      unfold d at e
      have h : i.val + 1 = j.val + 1 := by exact_mod_cast e
      exact Fin.ext (Nat.add_right_cancel h)
    · intro i
      unfold d
      exact_mod_cast Nat.succ_ne_zero i.val
  have iffOpen := (generic_projection (cert m)).mono
    fun u e => (exists_cert u).trans e
  obtain ⟨_,h,s⟩ := open_hits iffOpen (split_near ok)
  exact iffOpen.mono fun _ e => e.mpr (h.mp s)

end SP03.Pencil
end
