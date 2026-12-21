module
public import SP03.CentralArcs
public import SP03.Blocks

/-! Orthogonal symplectic direct sums preserve the two central tests.
The rank of the centre and the squared distance both add. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m n : ℕ} {A C : ComplexMat m} {B D : ComplexMat n}

theorem block_zero (m n : ℕ) : block (0 : ComplexMat m) (0 : ComplexMat n) = 0 := by
  simp [block,fromBlocks_zero]

theorem block_one (m n : ℕ) : block (1 : ComplexMat m) (1 : ComplexMat n) = 1 := by
  ext i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  rw [block_apply]
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem block_add (A C : ComplexMat m) (B D : ComplexMat n) :
    block A B + block C D = block (A+C) (B+D) := by
  rw [← sub_neg_eq_add,block_neg,block_sub,sub_neg_eq_add,sub_neg_eq_add]

theorem block_trace (A : ComplexMat m) (B : ComplexMat n) :
    (block A B).trace=A.trace+B.trace := by
  rw [← trace_fromBlocks A (0 : Matrix (Idx m) (Idx n) ℂ) (0 : Matrix (Idx n) (Idx m) ℂ) B]
  symm
  exact Fintype.sum_equiv (mergeIdx m n) _ _ fun i => (block_apply A B i i).symm

theorem block_rank (A : ComplexMat m) (B : ComplexMat n) :
    (block A B).rank=A.rank+B.rank := by
  obtain ⟨C,e,s⟩ := (exact_rank A _).mp rfl
  obtain ⟨D,f,t⟩ := (exact_rank B _).mp rfl
  refine (exact_rank _ _).mpr ⟨block C D,?_,?_⟩
  · rw [block_mul,block_mul,e,f]
  · rw [block_mul,block_trace,s,t,Nat.cast_add]

theorem block_sp (a : Sp A) (b : Sp B) : Sp (block A B) := by
  rw [Sp,block_tr,← block_std,block_mul,block_mul,block_inj]
  exact ⟨a,b⟩

theorem block_normal (a : normalEq A C) (b : normalEq B D) :
    normalEq (block A B) (block C D) := by
  rw [normalEq,block_tr,block_tr,← block_std,block_mul,block_mul,block_mul,block_mul,
    a.1,b.1,block_zero,skew,block_tr,block_neg,block_inj]
  exact ⟨rfl,a.2,b.2⟩

theorem block_incident (a : incident A C) (b : incident B D) :
    incident (block A B) (block C D) := by
  refine ⟨block_normal a.1 b.1,?_⟩
  rw [block_tr,block_tr]
  exact block_normal a.2 b.2

theorem block_central (a : central A C) (b : central B D) :
    central (block A B) (block C D) := by
  rw [incident_iff,block_sub]
  exact block_incident (incident_iff.mp a) (incident_iff.mp b)

theorem block_bar (A : ComplexMat m) (B : ComplexMat n) :
    bar (block A B) = block (bar A) (bar B) := by
  ext i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  simp only [bar,RingHom.mapMatrix_apply,Matrix.map_apply,block_apply]
  cases i <;> cases j <;> simp

theorem block_poly {G : ℂ → ComplexMat m} {H : ℂ → ComplexMat n} (g : PolyMat G) (h : PolyMat H) :
    PolyMat fun t => block (G t) (H t) := by
  intro i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  simp only [block_apply]
  cases i <;> cases j
  · exact g _ _
  · exact .const _
  · exact .const _
  · exact h _ _

theorem block_path {G : ℂ → ComplexMat m} {H : ℂ → ComplexMat n} (g : orbitPath G)
    (h : orbitPath H) : orbitPath fun t => block (G t) (H t) :=
  ⟨block_poly g.1 h.1,by simp only [g.2.1,h.2.1,block_one],fun t => block_sp (g.2.2 t) (h.2.2 t)⟩

def inBlock (m n : ℕ) : Mask (m+n) := fun i =>
  ((mergeIdx m n).symm i.1).isLeft == ((mergeIdx m n).symm i.2).isLeft

def projL (m n : ℕ) (U : ComplexMat (m+n)) : ComplexMat m :=
  U.submatrix (fun i => mergeIdx m n (.inl i)) (fun i => mergeIdx m n (.inl i))
def projR (m n : ℕ) (U : ComplexMat (m+n)) : ComplexMat n :=
  U.submatrix (fun i => mergeIdx m n (.inr i)) (fun i => mergeIdx m n (.inr i))

theorem block_supported (A : ComplexMat m) (B : ComplexMat n) :
    supported (inBlock m n) (block A B) := by
  rintro ⟨i,j⟩
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  cases i <;> cases j <;> simp [inBlock,flat,block_apply]

theorem overlay_proj (m n : ℕ) (U : ComplexMat (m+n)) :
    overlay (inBlock m n) (block (projL m n U) (projR m n U)) U = U := by
  ext i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  cases i <;> cases j <;> simp [overlay,inBlock,matrixOf,flat,block_apply,projL,projR]

end SP03.Series
end
