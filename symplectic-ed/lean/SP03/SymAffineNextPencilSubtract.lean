module
public import SP03.SymAffineNextPencilCore

/-! A commutator row is a difference of two matrix products. Adding
1009 times two million in each digit before subtracting keeps every
intermediate digit nonnegative and strictly below the packing base. -/
@[expose] public section
namespace SP03.SymAffine.Next.P6
open High.Dense SymRank Matrix
open SymHidden (row between)
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

abbrev beta (a : Table) := (mat10 a : Matrix J T k)
abbrev expanded (z : Table) := (mat34 z : Matrix T L k)
abbrev relations (c : Table) := (mat34 c : Matrix R L k)
abbrev weights (a : Table) := (mat10 a : Matrix R R k)
abbrev reduced (x : Table) := (mat34 x : Matrix T Size k)

private theorem pack_ext {n : ℕ} {f g : ℕ → ℕ} (e : ∀ i<n, f i = g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,e 0 (by omega),ih (f:=fun j => f (j+1)) (g:=fun j => g (j+1))
      (fun j hj => e _ (by omega))]

abbrev offset := 1009 * 2000000

private theorem subtract {n : ℕ} {f g : ℕ → ℕ}
    (e : ∀ i<n, g i ≤ offset) :
    pack n f + mask n offset - pack n g = pack n (fun i => f i + offset - g i) := by
  have t : pack n f + mask n offset =
      pack n (fun i => f i + offset - g i) + pack n g := by
    rw [mask_pack,← one_mul (pack n (fun _ => offset)),pack_add,
      ← one_mul (pack n g),pack_add]
    exact pack_ext fun i hi => by
      specialize e i hi
      omega
  exact Nat.sub_eq_of_eq_add t

private theorem bound {b : List ℕ} (hk : b.length = 1569)
    (h : b.all (valid 1717 1023) = true) (w j : ℕ) (hj : j<1717) :
    dot 1569 w b j ≤ offset := by
  have g : dot 1569 w b j ≤ ∑ _ : Fin 1569, 1024 * 1024 := by
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul
      (Nat.mod_lt _ (by decide : 0 < 1024)).le ?_
    have hi : i.val < b.length := hk.symm ▸ i.isLt
    have a := List.all_eq_true.mp h _ (List.getElem_mem hi)
    rw [index,getElem?_pos b i.val hi,Option.getD_some]
    exact ((valid_ok a (by decide)).2 j hj).trans (by decide)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at g
  exact g.trans (by decide)

private theorem dot_mul (a b : Table) (j : J) (r : L) :
    (dot 1569 (row a j.val) b.toList r.val : k) = (beta a * expanded b) j r := by
  simp only [dot,Nat.cast_sum,Nat.cast_mul,Matrix.mul_apply,expanded,beta,mat10,mat34,
    matrix10,matrix34,of_apply,index,SymHidden.row,Array.getElem?_toList]

theorem diff_row {a b y z c : Table} {i : R} {j : J}
    (hy : rightOK 1569 1717 y = true) (hz : rightOK 1569 1717 z = true)
    (ok : compareRow a b y z c i.val j.val = true) (r : L) :
    relations c i r = (beta a * expanded y) j r - (beta b * expanded z) j r := by
  rw [rightOK,Bool.and_eq_true,beq_iff_eq] at hy hz
  have ly : y.toList.length = 1569 := by rw [Array.length_toList,hy.1]
  have lz : z.toList.length = 1569 := by rw [Array.length_toList,hz.1]
  let f := dot 1569 (row a j.val) y.toList
  let g := dot 1569 (row b j.val) z.toList
  have by' : ∀ m<1717, f m ≤ offset := bound ly hy.2 _
  have bz' : ∀ m<1717, g m ≤ offset := bound lz hz.2 _
  rw [compareRow,contract_ok ly hy.2,contract_ok lz hz.2,subtract bz'] at ok
  have u := agrees_ok ok (by
    intro m hm
    have f' := by' m hm
    change f m + offset - g m < High.Dense.base
    unfold offset High.Dense.base at *
    omega) r.isLt
  rw [← dot_mul,← dot_mul]
  change (lane (row c i.val) r.val : k) = (f r.val : k) - (g r.val : k)
  have pos : g r.val ≤ f r.val + offset :=
    (bz' _ r.isLt).trans (Nat.le_add_left _ _)
  have hzero : (offset : k) = 0 := by decide
  change ((f r.val + offset - g r.val : ℕ) : k) = _ at u
  rw [← u,Nat.cast_sub pos,Nat.cast_add,hzero,add_zero]

#print axioms diff_row
end SP03.SymAffine.Next.P6
