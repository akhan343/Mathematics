module
public import SP03.SymAffineNextPencilCommute

/-! The inverse calculation reduces every first-invariant product and
the first 148 second-invariant products. Commutation gives the remaining
rows of the second pencil. These products also establish the complete
degree-six span by the ordered multiplication lemma. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.P6
open High.Dense SymRank Matrix
open SymHidden (row between)
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def Rows (x : Table) (i : Fin 11) : Prop :=
  ∀ t : T, g i * P t - applyRow (reduced x) H t ∈ U₅

variable {x w : Table}

theorem rows_x (h : Known x w) (free : between 0 220 (retained x)) : Rows x 0 := by
  intro t
  refine Fin.addCases (m:=1349) (n:=220) (fun i => ?_) (fun j => ?_) t
  · let m : R := Fin.natAdd 148 i
    have e := h m
    have c (j : Size) : chosen x w m j = reduced x (Fin.castAdd 220 i) j := by
      change (lane (select x w (148+i.val)) j.val : k) = (lane (row x i.val) j.val : k)
      rw [select,ite_eq_right (by omega : ¬148+i.val < 148),Nat.add_sub_cancel_left]
    have f : (Fin.castAdd 220 m : L) = Fin.natAdd 148 (Fin.castAdd 220 i) := Fin.ext rfl
    rwa [f,back,eq_row H c] at e
  have v := beq_iff_eq.mp (free j.val (Nat.zero_le _) j.isLt)
  have r : applyRow (reduced x) H (Fin.natAdd 1349 j) = H j := by
    simp only [applyRow,reduced,mat34,matrix34,of_apply,Fin.val_natAdd,v]
    simpa only [Nat.cast_one,one_smul] using row_unit (by decide : 1<High.Dense.base) j H
  have u : g 0 * P (Fin.natAdd 1349 j) = H j := (High.extract6 j _ rfl).symm
  rw [r,u,sub_self]
  exact U₅.zero_mem

theorem product {a : Table} {i r : Fin 11} (b : High.Beta.Valid a i)
    (act : Rows x r) (j : J) :
    g r * (g i * W j) - applyRow (beta a * reduced x) H j ∈ U₅ := by
  have u := U₅.add_mem (base_product (r:=r) b j)
    (transfer_row U₅ (beta a) (x:=g r) (v:=P) (C:=reduced x) (p:=H) act j)
  rwa [sub_add_sub_cancel] at u

theorem rows_y (b : High.Beta.Valid High.Beta.a1 1)
    (h : Known x w) (left : Rows x 0) (valid : rightOK 1569 220 x = true)
    (test : between 0 1421 (reduceY x w)) : Rows w 1 := by
  intro t
  refine Fin.addCases (m:=148) (n:=1421) (fun i => ?_) (fun j => ?_) t
  · let m : R := Fin.castAdd 1349 i
    have e := h m
    have c (j : Size) : chosen x w m j = reduced w (Fin.castAdd 1421 i) j := by
      change (lane (select x w i.val) j.val : k) = (lane (row w i.val) j.val : k)
      rw [select,ite_eq_left i.isLt]
    have f : (Fin.castAdd 220 m : L) = Fin.castAdd 1569 i := Fin.ext rfl
    rwa [f,front,eq_row H c] at e
  have a : beta High.Beta.a1 * reduced x =
      (matrix34 (fun i => row w (148+i)) : Matrix J Size k) := cert (by decide) valid test
  have e (d : Size) :
      reduced w (Fin.natAdd 148 j) d = (beta High.Beta.a1 * reduced x) j d :=
    (congrFun (congrFun a j) d).symm
  rw [eq_row H e,Pback,mul_left_comm]
  exact product b left j

theorem row_in {i : Fin 11} (r : Rows x i) (t : T) : g i * P t ∈ High.highSpace := by
  have m : applyRow (reduced x) H t ∈ listSpan k H :=
    row_mem _ _ _ (in_list k H) t
  exact Submodule.mem_sup.mpr ⟨_,r t,_,m,sub_add_cancel _ _⟩

theorem cover (old : U₅ ≤ High.lowSpace) (left : Rows x 0) (right : Rows w 1) :
    step g U₅ ≤ High.highSpace := by
  refine High.six_into old le_rfl ?_
  intro i j h
  unfold High.count6 at h
  split_ifs at h with a b
  · have t : i=0 := Fin.ext a
    rw [t]
    exact row_in left ⟨j.val,by omega⟩
  · have t : i=1 := Fin.ext b
    rw [t]
    exact row_in right ⟨j.val,by omega⟩
  omega

#print axioms rows_x
#print axioms rows_y
#print axioms cover
end SP03.SymAffine.Next.P6
end
