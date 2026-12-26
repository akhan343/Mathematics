module
public import SP03.SymAffineNextFullLinear

/-! Sparse row combinations and exact reduction modulo 1009 in parallel.
Each of at most six factors uses at most 32 terms, giving a uniform
carry bound for every component. -/
@[expose] public section
namespace SP03.SymAffine.Next.Full
open SymHidden SymRank
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def individual (v j : ℕ) : Cells → ℕ
  | [] => 0
  | (r,x)::xs => SymHidden.read v r * digit x j + individual v j xs

def good (xs : Cells) := xs.all fun z => decide (z.1<64) && valid 1023 z.2

theorem valid_cells {xs : Cells} (b : small xs = true) : good xs = true :=
  (Bool.and_eq_true_iff.mp b).2

theorem cell_data {r x : ℕ} {xs : Cells} (b : good ((r,x)::xs) = true) :
    (r<64 ∧ valid 1023 x = true) ∧ good xs = true := by
  simpa only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using b

theorem zero_pack (r : ℕ) : pack r (fun _ => 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pack,ih]; simp

theorem cell_pack {xs : Cells} (b : good xs = true) (v : ℕ) :
    eval v xs = pack count (fun j => individual v j xs) := by
  induction xs with
  | nil =>
    simp only [eval,individual,zero_pack]
  | cons z xs ih =>
    obtain ⟨r,x⟩ := z
    obtain ⟨⟨_,vld⟩,ok⟩ := cell_data b
    rw [eval,add_comm,ih ok]
    conv => lhs; rhs; rhs; rw [(valid_ok vld (by decide)).1]
    rw [pack_add]
    apply congrArg (pack count)
    funext j
    rw [individual,add_comm]

theorem cell_limit {xs : Cells} (b : good xs = true) (v j : ℕ) (hj : j<count) :
    individual v j xs ≤ xs.length*(1024*1024) := by
  induction xs with
  | nil => simp [individual]
  | cons z xs ih =>
    obtain ⟨r,x⟩ := z
    obtain ⟨⟨_,vld⟩,ok⟩ := cell_data b
    have hc : SymHidden.read v r ≤ 1024 := (Nat.mod_lt _ (by decide : 0 < 1024)).le
    have hx : digit x j ≤ 1024 := ((valid_ok vld (by decide)).2 j hj).trans (by decide)
    rw [List.length_cons,Nat.succ_mul,individual,add_comm]
    exact Nat.add_le_add (ih ok) (Nat.mul_le_mul hc hx)

def factor (cs : Keys) (a : Coeff) (s j : ℕ) :=
  if s < grid then individual (cs (s%w)) j (a (s/w)) else 0

def lane (cs rev : Keys) (a : Coeff) (i d j : ℕ) :=
  ∑ r : Fin d, factor cs a (split rev i r.val) j

variable {cs rev out : Keys} {a : Coeff}
    (b : between 0 w (fun i => small (a i)))
    (prod : between 0 N (productTest cs rev out a))

include b in
theorem term_pack (s : ℕ) : term cs a s = pack count (factor cs a s) := by
  by_cases hs : s < grid
  · rw [term,ite_eq_left hs,cell_pack (valid_cells (b (s/w) (Nat.zero_le _)
      (by unfold grid w at *;omega)))]
    apply congrArg (pack count)
    funext j
    rw [factor,ite_eq_left hs]
  rw [term,ite_eq_right hs,show factor cs a s = (fun _ => 0) from
    funext (fun j => by rw [factor,ite_eq_right hs]),zero_pack]

include b in
theorem lane_pack (i d : ℕ) : aggregate cs rev a i d = pack count (lane cs rev a i d) := by
  induction d with
  | zero =>
    rw [aggregate,show lane cs rev a i 0 = fun _ => 0 from funext (fun j => by simp [lane]),
      zero_pack]
  | succ d ih =>
    rw [aggregate,ih,term_pack b,← one_mul (pack count (factor _ _ _)),pack_add]
    apply congrArg (pack count)
    funext j
    rw [one_mul,lane,lane,Fin.sum_univ_castSucc (n:=d)]
    rfl

include b in
theorem lane_limit (i j : ℕ) (hj : j<count) :
    lane cs rev a i 6 j ≤ 6*32*(1024*1024) := by
  have hm (s : ℕ) : factor cs a s j ≤ 32*(1024*1024) := by
    rw [factor]
    split_ifs with e
    · have h₀ := b (s/w) (Nat.zero_le _) (by unfold grid w at *;omega)
      exact (cell_limit (valid_cells h₀) _ _ hj).trans (Nat.mul_le_mul_right _
        (of_decide_eq_true (Bool.and_eq_true_iff.mp h₀).1))
    exact Nat.zero_le _
  refine le_trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun r _ => hm (split rev i (r : Fin 6).val))) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  decide

include b prod in
theorem component (i : Fin N) (j : Fin n) :
    (∑ d : Fin 6, (factor cs a (split rev i.val d.val) j.val : k)) +
      (digit (extra out i.val) j.val : k) =
    if i.val=j.val then 1 else 0 := by
  have e := prod i.val (Nat.zero_le _) i.isLt
  rw [productTest,Bool.and_eq_true] at e
  obtain ⟨hx,hy⟩ := valid_ok e.1 (by decide)
  have t := e.2
  rw [lane_pack b,hx,← one_mul (pack count (digit _)),pack_add] at t
  have c := residual_ok t (by
    intro l hl
    rw [one_mul]
    exact (Nat.add_le_add (lane_limit b _ _ hl) (hy l hl)).trans_lt (by decide)) j.val
    (j.isLt.trans (by decide : n<count))
  have h (v : k) : (if (if i.val<n then i.val else count)=j.val then v else 0) =
      if i.val=j.val then v else 0 := by
    have g := j.isLt.trans (by decide : n<count)
    split_ifs <;> first | rfl | omega
  simpa only [one_mul,Nat.cast_add,lane,Nat.cast_sum,h] using c

theorem combine {pairs : Keys} (r : ∀ i : Fin 64, q (affine cs pairs i) = 0)
    (m j : ℕ) {xs : Cells} (hx : good xs = true) :
    (∑ t : Fin w, (individual (cs t.val) j xs : k) • image (word (raw pairs m t.val))) = 0 := by
  induction xs with
  | nil => simp [individual]
  | cons z xs ih =>
    obtain ⟨i,x⟩ := z
    obtain ⟨⟨hi,_⟩,ok⟩ := cell_data hx
    simp only [individual,Nat.cast_add,add_smul,Finset.sum_add_distrib,ih ok,add_zero,
      Nat.cast_mul,mul_smul,smul_comm _ (digit x j : k)]
    have v : image (col pairs m * affine cs pairs ⟨i,hi⟩) = 0 := by
      change π (q _) = 0
      rw [map_mul,r,mul_zero,map_zero]
    have eq (t : Fin w) : word (raw pairs m t.val) = col pairs m * col pairs t.val :=
      by simp [word,raw,col,letters]
    simp only [eq]
    rw [← Finset.smul_sum]
    have u := congrArg (fun z => (digit x j : k) • z) v
    simpa only [affine,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,lin,smul_zero] using u

#print axioms combine
#print axioms component
end SP03.SymAffine.Next.Full
end
