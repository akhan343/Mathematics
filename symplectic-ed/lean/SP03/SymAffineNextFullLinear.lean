module
public import SP03.SymAffineNextFullCore
public import SP03.SymAffineThird

/-! The 561 columns are the 528 quadratic columns followed by the 32
letters and the unit. The affine linear part is checked against the
same marked chart and the original critical equation. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Full
open SymmetricCut SymmetricCut.Compressed PrimeFiber PrimeLift SymRank
open SymHidden Matrix MvPolynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

abbrev letters (pairs : Keys) (i : ℕ) := SymAffine.decode 2 (pairs i)
abbrev col (pairs : Keys) (i : ℕ) := word (letters pairs i)
abbrev lin (cs : Keys) (r t : ℕ) : k := SymHidden.read (cs t) r

def affine (cs pairs : Keys) (r : Fin 64) : S :=
  ∑ t : Fin w, lin cs r.val t.val • col pairs t.val

def aux (a i j : ℕ) :=
  neg (sign j (SymHidden.total 8 fun b =>
    input b i * get (row SymBoundary.Tables.basis a) b (bar j)))

def tailTest (cs : Keys) (a : ℕ) :=
  all 64 fun r =>
    SymHidden.read (cs (528+a)) r == (aux a (r/8) (r%8) + aux a (r%8) (r/8))%1009

def Frame (a : Var) := Marked.dᵀ * SymBoundary.decode SymBoundary.Tables.basis a * Jm k

theorem aux_cast (a : Var) (i j : Ix) : (aux a.val (num i) (num j) : k) = Frame a i j := by
  rw [aux,SymBoundary.negative,cast_sign,cast_total,Frame,J_right]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,SymBoundary.data_eq,SymBoundary.decode,
    of_apply,Nat.cast_mul,num_dual]

variable {cs pairs tags : Keys}
    (shape : between 0 w (signed pairs tags))
    (cols : between 0 528 (ctest cs))
    (tail : between 0 32 (tailTest cs))
    (unit : ∀ r : Fin 64, lin cs r.val 560 =
      -(Jm k) (Marked.pixel r).1 (Marked.pixel r).2)

include shape in
theorem col_first (t : Fin 528) : col pairs t.val = Third.column t := by
  have h := (Bool.and_eq_true_iff.mp (shape t.val (Nat.zero_le _) (by unfold w;omega))).2
  rw [ite_eq_left t.isLt,beq_iff_eq,
    show Third.pairIdx t.val = t from Fin.ext (Third.val_pair t.isLt)] at h
  rw [col,letters,h]
  simp [Third.column,SymBoundary.mon,word]

include shape in
theorem col_linear (a : Var) : col pairs (528+a.val) = X a := by
  have hi : a.val < 32 := a.isLt
  have h := (Bool.and_eq_true_iff.mp (shape (528+a.val) (Nat.zero_le _) (by unfold w;omega))).2
  rw [ite_eq_right (by omega : ¬528+a.val < 528),ite_eq_left (by omega : 528+a.val<560),
    beq_iff_eq,show 528+a.val-528=a.val by omega,
    show Third.letterNum a.val=a from Fin.ext (Nat.mod_eq_of_lt hi)] at h
  rw [col,letters,h]
  simp [word]

include shape in
theorem col_unit : col pairs 560 = 1 := by
  have h := (Bool.and_eq_true_iff.mp (shape 560 (Nat.zero_le _) (by decide))).2
  rw [ite_eq_right (by decide : ¬560<528),ite_eq_right (by decide : ¬560<560),beq_iff_eq] at h
  rw [col,letters,h]
  rfl

include cols in
theorem top (r : Fin 64) (t : Fin 528) : lin cs r.val t.val = Third.coeff r t := by
  rw [lin,beq_iff_eq.mp (each (cols t.val (Nat.zero_le _) t.isLt) r.val r.isLt)]
  rfl

include tail in
theorem low (r : Fin 64) (a : Var) : lin cs r.val (528+a.val) =
    Frame a (Marked.pixel r).1 (Marked.pixel r).2 +
    Frame a (Marked.pixel r).2 (Marked.pixel r).1 := by
  obtain ⟨l,m⟩ := SymBoundary.num_pixel r
  have h := beq_iff_eq.mp (each (tail a.val (Nat.zero_le _) a.isLt) r.val r.isLt)
  rw [lin,h,ZMod.natCast_mod,Nat.cast_add,← l,← m,aux_cast,aux_cast]

include shape cols tail unit in
theorem expand (r : Fin 64) :
    affine cs pairs r = Third.relation r +
    ((∑ a : Var, (Frame a (Marked.pixel r).1 (Marked.pixel r).2 +
      Frame a (Marked.pixel r).2 (Marked.pixel r).1) • (X a : S)) +
      (-(Jm k) (Marked.pixel r).1 (Marked.pixel r).2) • (1 : S)) := by
  rw [affine,Fin.sum_univ_add (a:=528) (b:=32+1),Fin.sum_univ_add (a:=32) (b:=1)]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Fintype.sum_unique,show (default : Fin 1).val = 0 from rfl,Nat.add_zero,
    show 528+32=560 from rfl,col_first shape,col_linear shape,col_unit shape,top cols,
    low tail,unit,Third.relation]


abbrev D := Marked.Tail.f.mapMatrix (data sample)
abbrev Y := Residue.matrix (data sample)
abbrev H := Dᵀ * Y * Jm Alg

abbrev HS := SymBoundary.constDᵀ * SymBoundary.assemble SymBoundary.Tables.basis * Jm S

theorem read_HS :
    HS = ∑ a : Var, (X a : S) • (algebraMap k S).mapMatrix (Frame a) := by
  have mapJ : (algebraMap k S).mapMatrix (Jm k) = Jm S := by
    rw [Jm,Jm,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  rw [HS,SymBoundary.assemble,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_smul,Matrix.smul_mul,Frame,map_mul,map_mul,mapJ]
  rfl

theorem H_entry (i j : Ix) : HS i j + HS j i =
    ∑ a : Var, (Frame a i j + Frame a j i) • (X a : S) := by
  rw [read_HS,Matrix.sum_apply,Matrix.sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← mul_add,mul_comm,
    Algebra.smul_def,map_add]
  rfl

theorem q_H (i j : Ix) : q (HS i j) = H i j := by
  have md : q.toRingHom.mapMatrix SymBoundary.constDᵀ = Dᵀ := by
    ext a b
    exact q.commutes (Marked.d b a)
  have mj : q.toRingHom.mapMatrix (Jm S) = Jm Alg := by
    rw [Jm,Jm,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  change (q.toRingHom.mapMatrix HS) i j = _
  rw [HS,map_mul,map_mul,md,mj,Third.read_chart]

theorem qtop (r : Fin 64) : q (Third.relation r) =
    (Jm Alg) (Marked.pixel r).1 (Marked.pixel r).2 -
    (H (Marked.pixel r).1 (Marked.pixel r).2 + H (Marked.pixel r).2 (Marked.pixel r).1) := by
  have e := Residue.point (data sample)
  change Yᵀ*Jm Alg*Y-Jm Alg+(((D-Y)ᵀ*Y*Jm Alg)+((D-Y)ᵀ*Y*Jm Alg)ᵀ) = 0 at e
  have t : quadratic Y = Jm Alg - (H+Hᵀ) := by
    rw [← sub_eq_zero,← e]
    simp only [PrimeLift.quadratic,H,Jm,transpose_sub,Matrix.sub_mul]
    abel
  rw [Third.as_quad]
  change q.toRingHom.mapMatrix (SymHidden.B (SymBoundary.assemble SymBoundary.Tables.basis)
    (SymBoundary.assemble SymBoundary.Tables.basis)) _ _ = _
  rw [B_map,Third.read_chart]
  change quadratic Y _ _ = _
  rw [t]
  rfl

include shape cols tail unit in
theorem relation (r : Fin 64) : q (affine cs pairs r) = 0 := by
  rw [expand shape cols tail unit,map_add,map_add,map_smul,map_one,qtop,← H_entry,map_add,q_H,q_H]
  have cast_unit (a : k) : a • (1 : Alg) = algebraMap k Alg a := by
    exact (Algebra.smul_def a (1 : Alg)).trans (mul_one _)
  rw [cast_unit,map_neg]
  have hj : (algebraMap k Alg) ((Jm k) (Marked.pixel r).1 (Marked.pixel r).2) = (Jm Alg) (Marked.pixel r).1 (Marked.pixel r).2 := by
    have t : (algebraMap k Alg).mapMatrix (Jm k) = Jm Alg := by
      rw [Jm,Jm,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
    exact congrArg (fun M : Mat 4 Alg => M (Marked.pixel r).1 (Marked.pixel r).2) t
  rw [hj]
  abel

#print axioms relation
end SP03.SymAffine.Next.Full
end
