module
public import SP03.SymAffineNextFullCollect
public import SP03.SymAffineBorder

/-! Combine the projected relations for all 524 right sides. The retained
words are read directly from the degree-five list, so the representatives
of the degree-four affine sector and all lower-order tails agree. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Full
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber SymHidden MvPolynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def named (pivs : Keys) (j : ℕ) :=
  decode 5 (row Words.low (1569+j)) == decode 4 (pivs (p+j))

theorem get (a : Array ℕ) (j : ℕ) (hj : j < a.size) : row a j = a[j] := by
  simp only [row,getElem?_pos a j hj,Option.getD_some]

theorem names {pivs : Keys} {m s : ℕ} (e : outputTest pivs m s = true) (b : s ≤ h) :
    between m s (named pivs) := by
  intro j lo hi
  have z : j-m < (((Words.low.toList.drop (1569+m)).take (s-m)).zip (List.range (s-m))).length := by
    simp only [List.length_zip,List.length_take,List.length_drop,Array.length_toList,
      List.length_range,Words.sizes.1]
    unfold h at b
    omega
  have t := List.all_eq_true.mp e _ (List.getElem_mem z)
  have u : 1569+j < Words.low.size := by rw [Words.sizes.1]; unfold h at b; omega
  simp only [List.getElem_zip,List.getElem_take,List.getElem_drop,Array.getElem_toList,
    List.getElem_range,show 1569+m+(j-m) = 1569+j by omega,show p+m+(j-m)=p+j by omega] at t
  rw [named,get _ _ u]
  exact t

theorem raised (i : Fin 11) (j : Fin 433) (hj : j.val < count4 i) : pos i j.val < n := by
  unfold pos
  dsimp only
  unfold count4 at hj
  unfold n
  split_ifs at * <;> omega

theorem named_input {pivs : Keys} (old : between 0 (11*433) (inputTest pivs))
    (i : Fin 11) (j : Fin 433) (hj : j.val < count4 i) :
    X (Marked.anchor i) * three j = word (decode 4 (pivs (pos i j.val))) := by
  have t := old (i.val*433+j.val) (Nat.zero_le _) (by omega)
  simp only [inputTest,show (i.val*433+j.val)/433=i.val by omega,
    show (i.val*433+j.val)%433=j.val by omega,
    show (⟨i.val%11,by omega⟩ : Fin 11)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
    ite_eq_left hj,beq_iff_eq] at t
  change word (Marked.anchor i :: Third.kept j.val) = _
  rw [ordered,t]

def value (pivs : Keys) (t : ℕ) := image (word (decode 4 (pivs t)))

theorem expand_tail {out pivs : Keys} (ok : between 0 h (named pivs)) (j : ℕ) :
    (∑ i : Fin N, (digit (extra out i.val) j : k) • value pivs i.val) =
    ∑ i : Fin 1854, (digit (out i.val) j : k) • image (four i) := by
  rw [Fin.sum_univ_add (a:=p) (b:=h)]
  have z (i : Fin p) : digit (extra out i.val) j = 0 := by
    rw [extra,ite_eq_left i.isLt]
    simp [digit]
  simp only [Fin.val_castAdd,z,Nat.cast_zero,zero_smul,Finset.sum_const_zero,zero_add,Fin.val_natAdd]
  apply Finset.sum_congr rfl
  intro i _
  have r := beq_iff_eq.mp (ok i.val (Nat.zero_le _) i.isLt)
  rw [extra,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
    value,← r]
  rfl

theorem solved {pivs pairs tags fwd rev out cs : Keys} {a : Coeff}
    (shape : between 0 w (signed pairs tags))
    (dir : between 0 grid (direct pivs pairs tags fwd rev))
    (back : between 0 slots (backward tags fwd rev))
    (r : ∀ i : Fin 64, q (affine cs pairs i) = 0)
    (b : between 0 w (fun i => small (a i)))
    (prod : between 0 N (productTest cs rev out a))
    (ok : between 0 h (named pivs))
    (j : Fin n) :
    value pivs j.val = ∑ i : Fin 1854, (digit (out i.val) j.val : k) • image (four i) := by
  have v := collect shape dir back (fun m t => (individual (cs t) j.val (a m) : k))
    (Finset.sum_eq_zero fun m _ =>
      combine r _ _ (valid_cells (b m.val (Nat.zero_le _) m.isLt)))
  have z : (∑ i : Fin N, (∑ d : Fin 6, (factor cs a (split rev i.val d.val) j.val : k)) •
      value pivs i.val) = 0 := by
    simpa only [factor,apply_ite Nat.cast,Nat.cast_zero,value] using v
  have e := congrArg (fun f : Fin N → k => ∑ i, f i • value pivs i.val)
    (funext (fun i => component b prod i j))
  let m : Fin N := ⟨j.val,j.isLt.trans (by decide : n < N)⟩
  have eq (i : Fin N) : i.val = j.val ↔ i = m := Fin.val_inj (a:=i) (b:=m)
  simpa only [add_smul,Finset.sum_add_distrib,z,zero_add,expand_tail ok,eq,ite_smul,zero_smul,
    one_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,m] using e.symm

#print axioms solved
end SP03.SymAffine.Next.Full
end
