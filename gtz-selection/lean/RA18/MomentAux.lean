module
public import RA18.FourthTensorDefs
@[expose] public section
/-! Jordan-product contractions in the normalized fourth-moment coordinates. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth
set_option maxHeartbeats 2000000

private lemma vector_form (V : Vec) (hV : (unflat V).IsSymm)
    (ht : (unflat V).trace = 0) :
    ∃ a b d e f, V = flat (CForm a b (-a-b) d e f) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := exists_cform hV
  rw [h] at ht
  norm_num [CForm, trace, Fin.sum_univ_three] at ht
  have he : c = -a-b := by linarith only [ht]
  rw [he] at h
  exact ⟨a,b,d,e,f,congrArg flat h⟩

theorem tr_k (X : Op) (h : Normal X) : (X - sqr E).trace = 6 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  norm_num [trace,Fintype.sum_prod_type,Fin.sum_univ_three, XForm,ixnum,sqr,E,flat, Matrix.one_apply]
  ring

theorem tr_jordan (X : Op) (V : Vec) (h : Normal X)
    (hV : (unflat V).IsSymm) (ht : (unflat V).trace = 0) :
    ((X - sqr E) * jordan V).trace = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  obtain ⟨u,v,w,x,y,rfl⟩ := vector_form V hV ht
  norm_num [trace,Fintype.sum_prod_type,Fin.sum_univ_three, Matrix.mul_apply, XForm,ixnum,
    sqr,E,flat, Matrix.one_apply,jordan,CForm]
  ring


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem tr_jordan_sq (X : Op) (V : Vec) (h : Normal X)
    (hV : (unflat V).IsSymm) (ht : (unflat V).trace = 0) :
    let P := X - sqr E
    (P * jordan V * jordan V).trace = (V ⬝ᵥ V) / 2 + (V ⬝ᵥ P *ᵥ V) / 6 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  obtain ⟨u,v,w,x,y,rfl⟩ := vector_form V hV ht
  norm_num [trace,Fintype.sum_prod_type,Fin.sum_univ_three, Matrix.mul_apply, XForm,ixnum,
    sqr,E,flat,Matrix.one_apply,jordan,CForm,dotProduct,mulVec]
  ring


private lemma dev_form (C : Mat) (hc : C.IsSymm) :
    ∃ a b d e f, dev C = CForm a b (-a-b) d e f := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := exists_cform hc
  refine ⟨a-(a+b+c)/3,b-(a+b+c)/3,d,e,f,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dev,mean,CForm,trace,Fin.sum_univ_three,Matrix.one_apply]
  ring

theorem g_symm (C : Mat) (hC : C.IsSymm) : (unflat (G C)).IsSymm := by
  obtain ⟨a,b,d,e,f,h⟩ := dev_form C hC
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unflat,G,U,usq,bvec,h,flat,CForm,pow_two,Matrix.mul_apply,
      Matrix.one_apply,Fintype.sum_prod_type,dotProduct,Fin.sum_univ_three] <;> ring

theorem g_trace (C : Mat) (hC : C.IsSymm) : (unflat (G C)).trace = 0 := by
  obtain ⟨a,b,d,e,f,h⟩ := dev_form C hC
  norm_num [trace,unflat,G,U,usq,bvec,h,flat,CForm,pow_two,Matrix.mul_apply,
    Matrix.one_apply,Fintype.sum_prod_type,dotProduct,Fin.sum_univ_three]
  ring

theorem norm_U (C : Mat) (hC : C.IsSymm) : (U C ⬝ᵥ U C) = usq C ^ 2 / 6 := by
  obtain ⟨a,b,d,e,f,h⟩ := dev_form C hC
  norm_num [U,usq,bvec,h,flat,CForm,pow_two,Matrix.mul_apply,
    Matrix.one_apply,Fintype.sum_prod_type,dotProduct,Fin.sum_univ_three]
  ring

theorem G_on_bvec (C : Mat) (hC : C.IsSymm) :
    jordan (G C) *ᵥ bvec C = mean C • U C + (usq C / 3) • bvec C := by
  obtain ⟨a,b,d,e,f,h⟩ := dev_form C hC
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [jordan,G,U,usq,bvec,h,flat,CForm,pow_two,Matrix.mul_apply,
      Matrix.one_apply,Fintype.sum_prod_type,dotProduct,mulVec,Fin.sum_univ_three] <;> ring

theorem P_symm (X : Op) (h : Normal X) : (X - sqr E).IsSymm := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  ext ⟨p,q⟩ ⟨r,s⟩
  rw [transpose_apply, Matrix.sub_apply, Matrix.sub_apply]
  congr 1
  · fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> rfl
  · exact mul_comm _ _

theorem jordan_symm (C : Mat) (hC : C.IsSymm) : (jordan (G C)).IsSymm := by
  have h (i j : J) : G C (i,j) = G C (j,i) := (g_symm C hC).apply j i
  ext ⟨p,q⟩ ⟨r,s⟩
  simp only [jordan,transpose_apply,of_apply]
  rw [h s q,h r p]
  simp only [show r = p ↔ p = r from eq_comm,show s = q ↔ q = s from eq_comm]
  ring

private def fullForm (b : Mat) (s : Ix → Ix → ℝ) : Op :=
  let a := s (0,0) (1,1)
  let a' := s (0,0) (2,2)
  let c := s (1,1) (2,2)
  let d := s (0,0) (0,1)
  let e := s (0,0) (0,2)
  let f := s (0,1) (1,1)
  let g := s (0,2) (2,2)
  let h := s (1,1) (1,2)
  let i := s (1,2) (2,2)
  let p := b 1 2 - h - i
  let q := b 0 2 - e - g
  let r := b 0 1 - d - f
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    !![b 0 0-a-a',a,a',d,e,p;
       a,b 1 1-a-c,c,f,q,h;
       a',c,b 2 2-a'-c,r,g,i;
       d,f,r,a,p,q;
       e,q,g,p,a',r;
       p,h,i,q,r,c]
  M.submatrix ixnum ixnum

theorem T_normal {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)
    (hb : Balanced A d) : Normal (T A d) := by
  let S := T A d
  let B : Mat := Matrix.of fun j k => ∑ i, d i * (A i ⬝ᵥ A i) * A i j * A i k
  have he : T A d = fullForm B S := by
    ext ⟨p,q⟩ ⟨r,s⟩
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
      simp [fullForm,ixnum,S,B,T,vv,← sum_sub_distrib,dotProduct,Fin.sum_univ_three] <;>
      refine sum_congr rfl fun i _ => ?_ <;> ring
  refine ⟨S (0,0) (1,1), S (0,0) (2,2), S (1,1) (2,2), S (0,0) (0,1),
    S (0,0) (0,2), S (0,1) (1,1), S (0,2) (2,2), S (1,1) (1,2), S (1,2) (2,2), ?_⟩
  apply he.trans
  norm_num [fullForm,B,hb 0 0,hb 1 1,hb 2 2,hb 0 1,hb 0 2,hb 1 2,XForm]

end RA18.Fourth
#print axioms RA18.Fourth.tr_jordan_sq
#print axioms RA18.Fourth.G_on_bvec
