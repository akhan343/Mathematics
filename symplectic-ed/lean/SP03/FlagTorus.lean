module
public import SP03.FlagRegular

/-! Classification of subspaces invariant under the simultaneous symplectic torus. Two elementary diagonal operations isolate each coordinate. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module
abbrev Space (n : ℕ) := Idx n → ℂ
abbrev Plane (n : ℕ) := Submodule ℂ (Space n)

def Torus (w : Space n) := ∀ i, w i * w i.swap = 1

def stable (P : Plane n) := ∀ w, Torus w → ∀ x ∈ P, (fun i => w i * x i) ∈ P

def scaleAt (i j : Idx n) : ℂ :=
  if j=i then 2 else if j=i.swap then 1/2 else 1

theorem swap_ne (i : Idx n) : i.swap ≠ i := by cases i <;> simp

theorem scaleAt_mem (i : Idx n) : Torus (scaleAt i) := by
  intro j
  by_cases h : j=i
  · subst j
    norm_num [scaleAt,swap_ne]
  by_cases g : j=i.swap
  · subst j
    norm_num [scaleAt,swap_ne]
  have e : j.swap ≠ i := by intro q; exact g (by rw [← q];simp)
  have f : j.swap ≠ i.swap := by intro q; exact h (by simpa using congrArg Sum.swap q)
  simp [scaleAt,h,g,e,f]

theorem axis_mem {P : Plane n} (h : stable P) {x : Space n} (e : x ∈ P)
    {i : Idx n} (a : x i ≠ 0) : Pi.single i 1 ∈ P := by
  let d : Space n := fun j => scaleAt i j*x j
  have t : d ∈ P := h _ (scaleAt_mem i) _ e
  let v := d-x
  have q : v ∈ P := P.sub_mem t e
  let u : Space n := fun j => scaleAt i j*v j
  have b : u ∈ P := h _ (scaleAt_mem i) _ q
  have s := P.smul_mem (1/(3*x i)) (P.sub_mem (P.smul_mem (2:ℂ) b) q)
  have k : (1/(3*x i)) • ((2:ℂ) • u - v) = Pi.single i (1:ℂ) := by
    funext j
    by_cases r : j=i
    · subst j; simp [u,d,v,scaleAt]; field_simp; ring
    · by_cases z : j=i.swap
      · simp [u,d,v,scaleAt,z,swap_ne]
      · simp [u,d,v,scaleAt,r,z]
  exact k ▸ s

def coord (s : Finset (Idx n)) : Plane n where
  carrier := {x | ∀ i ∉ s, x i=0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y a b i h; simp [a i h,b i h]
  smul_mem' := by
    rintro x y a i h; simp [a i h]

theorem mem_coord (s : Finset (Idx n)) (v : Space n) :
    v ∈ coord s ↔ ∀ i ∉ s, v i=0 := Iff.rfl

theorem coord_stable (s : Finset (Idx n)) : stable (coord s) := by
  intro w _ x a i h
  exact mul_eq_zero_of_right _ (a i h)

def supportPlane (P : Plane n) : Finset (Idx n) := by
  classical
  exact Finset.univ.filter fun i => Pi.single i (1:ℂ) ∈ P

theorem supported (P : Plane n) (i : Idx n) :
    i ∈ supportPlane P ↔ Pi.single i (1:ℂ) ∈ P := by
  simp [supportPlane]

theorem coord_axis (s : Finset (Idx n)) (i : Idx n) :
    Pi.single i (1:ℂ) ∈ coord s ↔ i ∈ s := by
  rw [mem_coord]
  constructor
  · intro h
    by_contra b
    simpa using h i b
  · intro h j e
    have u : j ≠ i := fun k => e (k ▸ h)
    simp [u]

theorem support_coord (s : Finset (Idx n)) : supportPlane (coord s) = s := by
  ext i; rw [supported,coord_axis]

theorem coord_support {P : Plane n} (a : stable P) : coord (supportPlane P) = P := by
  ext x
  rw [mem_coord]
  constructor
  · intro h
    have e : x = ∑ i : Idx n, x i • Pi.single i (1:ℂ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [e]
    refine P.sum_mem fun i _ => ?_
    by_cases p : i ∈ supportPlane P
    · exact P.smul_mem _ ((supported P i).mp p)
    · simp [h i p]
  · intro h i b
    by_contra v
    exact b ((supported P i).mpr (axis_mem a h v))

def restrictCoord (s : Finset (Idx n)) : coord s ≃ₗ[ℂ] (↥s → ℂ) where
  toFun x i := x.val i.val
  invFun y := ⟨fun i => if e : i∈s then y ⟨i,e⟩ else 0,by
    intro j h; simp [h]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ s
    · simp [h]
    · simp [h,x.property i h]
  right_inv x := by ext i; simp [i.property]
  map_add' x y := rfl
  map_smul' c x := rfl

theorem rank_coord (s : Finset (Idx n)) : finrank ℂ (coord s) = s.card := by
  rw [(restrictCoord s).finrank_eq]
  simp


end SP03.Series.Flags
end
