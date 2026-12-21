module
public import SP03.ThinFrames

/-! Transitivity on ordered isotropic frames, without assuming that
the ordinary symmetric Gram matrix of a frame is invertible. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m r : ℕ} {A B : Thin m r} {G : ComplexMat m}

theorem slide_action (w : Vec m) (c : ℂ) (i : Fin r) :
    (slide G w c * A).col i = (G*A).col i + (c * SP03.form w ((G*A).col i)) • w := by
  have g : SP03.form w ((G*A).col i) =
      ∑ j, SP03.form w (G.col j) * A j i := by
    change w ⬝ᵥ (std m ℂ *ᵥ (G *ᵥ A.col i)) = _
    rw [dotProduct_mulVec,dotProduct_mulVec]
    simp only [dotProduct,SP03.form,Matrix.vecMul,Matrix.col_apply]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.col_apply]
    ring
  rw [g]
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Matrix.mul_apply,
    slide,Matrix.of_apply,add_mul,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem frame_direction (a : IsFrame A) (b : IsFrame B) (i : Fin r) :
    ∃ w, SP03.form w (A.col i) ≠ 0 ∧ SP03.form w (B.col i) ≠ 0 ∧
      ∀ j, j ≠ i → A.col j = B.col j → SP03.form w (A.col j)=0 := by
  obtain ⟨x,u⟩ := a.dual i
  obtain ⟨y,v⟩ := b.dual i
  have xx : SP03.form x (A.col i) ≠ 0 := by simp [u]
  have yy : SP03.form y (B.col i) ≠ 0 := by simp [v]
  by_cases p : SP03.form x (B.col i)=0
  · by_cases q : SP03.form y (A.col i)=0
    · refine ⟨x+y,?_,?_,?_⟩
      · rwa [form_add_left,q,add_zero]
      · rwa [form_add_left,p,zero_add]
      · intro j k e
        rw [form_add_left,u,e,v,ite_eq_right (Ne.symm k),add_zero]
    exact ⟨y,q,yy,fun j k e => by rw [e,v,ite_eq_right (Ne.symm k)]⟩
  exact ⟨x,xx,p,fun j k _ => by rw [u,ite_eq_right (Ne.symm k)]⟩

def Aligned (A B : Thin m r) (G H : ComplexMat m) (i : Fin r) :=
  Sp H ∧ (H*A).col i=B.col i ∧ ∀ j, j≠i → (G*A).col j=B.col j → (H*A).col j=B.col j

theorem align_once (a : IsFrame A) (b : IsFrame B) (s : Sp G) (i : Fin r)
    (t : SP03.form (B.col i) ((G*A).col i) ≠ 0) :
    ∃ H, Aligned A B G H i := by
  let w := B.col i-(G*A).col i
  have n : SP03.form w ((G*A).col i) ≠ 0 := by
    rwa [show w=_ from rfl,form_sub_left,form_self,sub_zero]
  refine ⟨slide G w (SP03.form w ((G*A).col i))⁻¹,slide_sp s _ _,?_,?_⟩
  · rw [slide_action,inv_mul_cancel₀ n,one_smul]
    exact add_sub_cancel _ _
  · intro j _ e
    have z : SP03.form w ((G*A).col j)=0 := by
      rw [show w=_ from rfl,form_sub_left,(a.act s).orth,e,b.orth,sub_self]
    rw [slide_action,z,mul_zero,zero_smul,add_zero,e]

theorem align_frame (a : IsFrame A) (b : IsFrame B) (s : Sp G) (i : Fin r) :
    ∃ H, Aligned A B G H i := by
  by_cases p : SP03.form (B.col i) ((G*A).col i)=0
  · obtain ⟨w,l,v,k⟩ := frame_direction (a.act s) b i
    have z : SP03.form (B.col i) ((slide G w 1*A).col i) ≠ 0 := by
      rw [slide_action,form_add_right,p,zero_add,form_smul_right,one_mul,form_flip (B.col i)]
      exact mul_ne_zero l (neg_ne_zero.mpr v)
    obtain ⟨H,u,e,r⟩ := align_once a b (slide_sp s _ _) i z
    refine ⟨H,u,e,fun j h eq => r j h ?_⟩
    rw [slide_action,k j h eq,mul_zero,zero_smul,add_zero,eq]
  exact align_once a b s i p

theorem identity_sp (m : ℕ) : Sp (1 : ComplexMat m) := by simp [Sp]

theorem frame_orbit (a : IsFrame A) (b : IsFrame B) : ∃ G, Sp G ∧ G*A=B := by
  have step (S : Finset (Fin r)) :
      ∃ G, Sp G ∧ ∀ i ∈ S, (G*A).col i=B.col i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,identity_sp _,by simp⟩
    | @insert i S h ih =>
      obtain ⟨G,s,k⟩ := ih
      obtain ⟨H,u,e,w⟩ := align_frame a b s i
      refine ⟨H,u,?_⟩
      intro j t
      rcases Finset.mem_insert.mp t with rfl|v
      · exact e
      · exact w j (by rintro rfl; contradiction) (k j v)
  obtain ⟨G,s,g⟩ := step Finset.univ
  exact ⟨G,s,Matrix.ext fun i j => congrFun (g j (Finset.mem_univ _)) i⟩

theorem centre_orbit {Z U Y V : ComplexMat m}
    (a : central U Z) (b : central V Y) (e : Z.rank=Y.rank) :
    ∃ G H, Sp G ∧ Sp H ∧ G*Z*Hᵀ=Y := by
  obtain ⟨A,B,q,t,z⟩ := factor_central a e
  obtain ⟨C,D,c,d,y⟩ := factor_central b rfl
  obtain ⟨G,g,l⟩ := frame_orbit q c
  obtain ⟨H,h,r⟩ := frame_orbit t d
  exact ⟨G,H,g,h,by rw [z,← Matrix.mul_assoc,l,Matrix.mul_assoc,← transpose_mul,r]; exact y.symm⟩

end SP03.Series
end
