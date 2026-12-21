module
public import SP03.OddLength

/-! The sign on the isolated pair of the ten-parameter support. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching Triple.Census
namespace Split
variable {U : ComplexMat 4}

def perm : Fin (1+3) ≃ Fin 4 := Equiv.swap 0 2
abbrev L (i : Idx 1) := both perm (left 1 3 i)
abbrev H (i : Idx 3) := both perm (Matching.right 1 3 i)
def glue (X : ComplexMat 1) (Y : ComplexMat 3) := place perm (block X Y)
def first (X : ComplexMat 4) := X.submatrix L L
def tail (X : ComplexMat 4) := X.submatrix H H

theorem cases4 (i : Idx 4) : (∃ j,i=L j) ∨ (∃ j,i=H j) := by
  obtain ⟨a,rfl⟩ := (both perm).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx 1 3).surjective a
  rcases j with j|j
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

theorem glueXY (X : ComplexMat 1) (Y : ComplexMat 3) :
    (∀ i j, glue X Y (L i) (L j)=X i j) ∧ (∀ i j, glue X Y (H i) (H j)=Y i j) ∧
    ∀ i j, glue X Y (L i) (H j)=0 ∧ glue X Y (H j) (L i)=0 := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩ <;>
    simp only [glue,L,H,left,Matching.right,place_apply] <;> rw [SP03.block_apply]
  · rfl
  · rfl
  · rw [SP03.block_apply]; exact ⟨rfl,rfl⟩

def aligned (X : ComplexMat 4) :=
  ∀ i j, X (L i) (H j)=0 ∧ X (H j) (L i)=0
theorem join_parts (h : aligned U) : glue (first U) (tail U)=U := by
  obtain ⟨a,b,c⟩ := glueXY (first U) (tail U)
  ext i j
  rcases cases4 i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cases4 j with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact a i j
  · exact (c i j).1.trans (h i j).1.symm
  · exact (c j i).2.trans (h j i).2.symm
  · exact b i j

theorem marked (h : ∀ i j, (i,j)∉Cut.support → U i j=0) : aligned U := by
  have g : ∀ i j, (L i,H j) ∉ Cut.support ∧ (H j,L i) ∉ Cut.support := by decide +kernel
  exact fun i j => ⟨h _ _ (g i j).1,h _ _ (g i j).2⟩

def sg (i : Idx 4) : ℂ := if Pencil.halfIdx i=2 then -1 else 1

theorem sgL (i : Idx 1) : sg (L i)= -1 := by
  have p : ∀ i, Pencil.halfIdx (L i)=2 := by decide +kernel
  simp [sg,p]
theorem sgH (i : Idx 3) : sg (H i)=1 := by
  have p : ∀ i, Pencil.halfIdx (H i)≠2 := by decide +kernel
  simp [sg,p]

theorem invariant (h : aligned U) : ∀ i j, sg i*U i j*sg j=U i j := by
  intro i j
  rcases cases4 i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cases4 j with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp [sgL,sgH,fun i j => (h i j).1,fun i j => (h i j).2]

def signs (h : aligned U) : Signs U where
  s := sg
  sq := by intro i; unfold sg; split <;> simp
  data := invariant h
  form := by
    have z : glue (std 1 ℂ) (std 3 ℂ)=std 4 ℂ := by rw [glue,block_std,place_std]
    exact invariant (z ▸ (glueXY (std 1 ℂ) (std 3 ℂ)).2.2 : aligned (std 4 ℂ))

def turn (X : ComplexMat 4) := diagonal sg * X * diagonal sg
theorem act (h : aligned U) (X : ComplexMat 4) : (signs h).act X=turn X := rfl
theorem turn_iff (X : ComplexMat 4) : turn X=X ↔ aligned X := by
  have t (i j) : turn X i j = sg i*X i j*sg j := by rw [turn,mul_diagonal,diagonal_mul]
  refine ⟨fun e i j => ?_,fun h => Matrix.ext fun i j => (t i j).trans (invariant h _ _)⟩
  have a := t (L i) (H j)
  have b := t (H j) (L i)
  rw [e,sgL,sgH,neg_one_mul,mul_one] at a
  rw [e,sgL,sgH,one_mul,mul_neg_one] at b
  exact ⟨add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp a),
    add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp b)⟩

end Split

end SP03.Odd
