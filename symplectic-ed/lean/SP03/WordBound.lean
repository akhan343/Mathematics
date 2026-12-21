module
public import SP03.PolynomialPaths

/-! Every symplectic matrix is a product of at most four transvections
per symplectic pair. Zero steps pad to a single fixed length. -/
@[expose] public section
noncomputable section
namespace SP03.Sample
open Matrix
variable {m k : ℕ} {A B : ComplexMat m}

abbrev Word (m k : ℕ) := Fin k → Vec m × ℂ

def realize : (k : ℕ) → Word m k → ComplexMat m
  | 0, _ => 1
  | k+1, w => slide (realize k (Fin.tail w)) (w 0).1 (w 0).2

def lengthAt (k : ℕ) (A : ComplexMat m) := ∃ w, realize k w = A

theorem realize_sp (k : ℕ) (w : Word m k) : Sp (realize k w) := by
  induction k with
  | zero => rw [realize]; simp [Sp]
  | succ k ih => rw [realize]; exact slide_sp (ih _) _ _

theorem lengthAt.step (p : lengthAt k A) (v : Vec m) (c : ℂ) :
    lengthAt (k+1) (slide A v c) := by
  obtain ⟨w,rfl⟩ := p
  exact ⟨Fin.cons (v,c) w, by simp [realize]⟩

theorem lengthAt.pad (p : lengthAt k A) : lengthAt (k+1) A := by
  simpa using p.step 0 0

theorem direct_step (a : Sp A) (b : Sp B) (pa : lengthAt k A) (i : Idx m)
    (ne : form (B.col i) (A.col i) ≠ 0) :
    ∃ C, Sp C ∧ lengthAt (k+1) C ∧ C.col i = B.col i ∧
      ∀ j, A.col j = B.col j → C.col j = B.col j := by
  let d := B.col i - A.col i
  let c := (form d (A.col i))⁻¹
  refine ⟨slide A d c,slide_sp a d c,pa.step _ _,?_,?_⟩
  · have h : form d (A.col i) ≠ 0 := by rwa [show d = _ from rfl,form_sub_left,form_self,sub_zero]
    rw [slide_col,inv_mul_cancel₀ h,one_smul]
    exact add_sub_cancel _ _
  · intro j hj
    rw [slide_col,difference_fixes a b i j hj,mul_zero,zero_smul,add_zero,hj]

theorem double_step (a : Sp A) (b : Sp B) (pa : lengthAt k A) (i : Idx m) :
    ∃ C, Sp C ∧ lengthAt (k+2) C ∧ C.col i = B.col i ∧
      ∀ j, A.col j = B.col j → C.col j = B.col j := by
  by_cases h : A.col i = B.col i
  · exact ⟨A,a,pa.pad.pad,h,fun _ e => e⟩
  by_cases z : form (B.col i) (A.col i) = 0
  · obtain ⟨w,fix,l,r⟩ := find_direction a b i h
    have nz : form (B.col i) ((slide A w 1).col i) ≠ 0 := by
      rw [slide_col,form_add_right,form_smul_right,z,zero_add,one_mul,form_flip (B.col i)]
      exact mul_ne_zero l (neg_ne_zero.mpr r)
    obtain ⟨C,s,p,e,keep⟩ := direct_step (slide_sp a w 1) b (pa.step w 1) i nz
    refine ⟨C,s,p,e,fun j hj => keep j ?_⟩
    rw [slide_col,fix j hj,mul_zero,zero_smul,add_zero,hj]
  · exact direct_step a b pa.pad i z

theorem word_bound (b : Sp B) : lengthAt (4*m) B := by
  have go (S : Finset (Idx m)) :
      ∃ C, Sp C ∧ lengthAt (2*S.card) C ∧ ∀ j ∈ S, C.col j = B.col j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by simp [Sp],⟨0,rfl⟩,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨C,c,pc,w⟩ := ih
      obtain ⟨D,d,pd,e,keep⟩ := double_step c b pc i
      rw [Finset.card_insert_of_notMem hi,mul_add,mul_one]
      refine ⟨D,d,pd,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact e
      · exact keep j (w j hj)
  obtain ⟨C,_,p,h⟩ := go Finset.univ
  have e : C = B := Matrix.ext fun i j => congrFun (h j (Finset.mem_univ j)) i
  rw [e,Finset.card_univ,show Fintype.card (Idx m)=m+m by simp [Idx],
    show 2*(m+m)=4*m by omega] at p
  exact p

end SP03.Sample
end
