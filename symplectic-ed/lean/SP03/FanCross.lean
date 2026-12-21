module
public import SP03.FanSigns

/-! Choose a shift direction independently of a finite list on the complementary block. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

open Filter Topology
variable {m n l r : ℕ}

/-- A regular point fixed along a line of diagonal data. Every coordinate
of the direction moves, allowing the off-diagonal blocks to be controlled. -/
structure Line (r : ℕ) where
  origin : Data r
  direction : Data r
  point : ComplexMat (r+1)
  plain : Plain point
  symmetric : pointᵀ=point ∧ Triple.mirror point=point
  nz : ∀ i, direction i ≠ 0
  critical_at : ∀ t : ℂ, critical (diagonal (origin+t • direction)) point
  regular : Function.Injective (linOp (diagonal origin) point)
  fixed_point : ∀ δ : Derivation ℚ ℂ ℂ, md δ point=0
  scalars : ∀ (δ : Derivation ℚ ℂ ℂ) i, δ (direction i)=0
  shift : ∀ {δ : Derivation ℚ ℂ ℂ} {t : ℂ}, δ t=1 →
    md δ (diagonal (origin+t • direction))=diagonal direction

variable (T : Line r)
def Line.along (T : Line r) (t : ℂ) := T.origin+t • T.direction

def Joint (a : Idx m → ℂ) (b : Idx n → ℂ) (X : ComplexMat m) (Y : ComplexMat n) :=
  critical (block (diagonal a) (diagonal b)) (block X Y) ∧
  Function.Injective (linOp (block (diagonal a) (diagonal b)) (block X Y))

theorem joint {t : ℂ} {b : Idx n → ℂ} {Y : ComplexMat n}
    (g : Good (T.along t) T.point) (h : Good b Y)
    (δ : Derivation ℚ ℂ ℂ) (p : δ t=1) (q : ∀ i, δ (b i)=0) :
    Joint (T.along t) b T.point Y := by
  have v : md δ (diagonal b)=0 := by
    rw [md_diag]
    ext i j
    simp [diagonal_apply,q]
  have y := fixed h.1 h.2 (D:=δ) (by simp [v,skew])
  refine ⟨block_critical g.1 h.1,block_kernel δ (diagonal fun i => (T.direction i)⁻¹)
    ?_ ?_ (T.fixed_point _) v y h.1.1 g.2 h.2⟩
  · rw [Line.along,T.shift p,diagonal_transpose,diagonal_mul_diagonal]
    ext i j
    by_cases e : i=j <;> simp [e,T.nz,Matrix.one_apply]
  · rw [md_diag]
    have k (i) : δ (T.direction i)⁻¹=0 := by
      have a := congrArg δ (mul_inv_cancel₀ (T.nz i))
      have w : δ (T.direction i)=0 := (T.scalars δ) _
      rw [Derivation.leibniz,w,smul_eq_mul,smul_zero,add_zero,
        Derivation.map_one_eq_zero] at a
      exact (mul_eq_zero.mp a).resolve_left (T.nz i)
    ext i j
    simp [diagonal_apply,k]

theorem cv_diag (n : ℕ) : Continuous (diagonal (n:=Idx n) (α:=ℂ)) := by
  apply continuous_matrix
  intro i j
  simp only [diagonal_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

theorem start (s : Supply n l) :
    ∃ (a : Data r) (b : Idx n → ℂ) (Y : Fin l → ComplexMat n),
      Good a T.point ∧ AlgebraicIndependent ℚ b ∧ Function.Injective Y ∧
      ∀ i, Good b (Y i) ∧ Joint a b T.point (Y i) := by
  let V := Option (Idx n) → ℂ
  let A (x : V) := diagonal (T.along (x none))
  have hv : Continuous A := (cv_diag _).comp (show Continuous
    (fun x : V => T.along (x none)) by unfold Line.along; fun_prop)
  have k : A 0 = diagonal T.origin := by change diagonal (T.origin + (0:ℂ) • T.direction) = _; rw [zero_smul,add_zero]
  have h := near_regular (t:=(0:V)) hv.continuousAt (continuousAt_const (y:=T.point))
    (by rw [k]; exact T.regular)
  obtain ⟨x,u,r⟩ := independent_near (0:V) h
  let b := x ∘ some
  have ai := u.comp some (Option.some_injective _)
  obtain ⟨Y,y,g⟩ := s _ ai
  obtain ⟨δ,a⟩ := independent_free u (fun i => if i.isSome then 0 else 1)
  have w : Good (T.along (x none)) T.point := ⟨T.critical_at _,r⟩
  exact ⟨_,b,Y,w,ai,y,fun i => ⟨g i,joint T w (g i) δ (a none) (fun j => a (some j))⟩⟩

end SP03.Fan
