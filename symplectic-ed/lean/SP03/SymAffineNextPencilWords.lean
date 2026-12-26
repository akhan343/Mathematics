module
public import SP03.SymAffineNextPencilReduced

/-! Both batches of quintics used in the closing pencil are products
of a single invariant with a retained quartic. The checked word codes
determine which rows of the degree-five multiplication tables to use. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.P6
open High.Dense SymRank Matrix
open SymHidden (row between)
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def uPick (i : Size) : J := ⟨uIndex i.val,by unfold uIndex;split_ifs <;> omega⟩
def vPick (i : Pivot) : J := ⟨vIndex i.val,by unfold vIndex;omega⟩

theorem u_repr (e : between 0 220 uWord) (i : Size) :
    image (u i) = g (uVar i.val) * W (uPick i) := by
  have h := beq_iff_eq.mp (e i.val (Nat.zero_le _) i.isLt)
  let r : Fin 1854 := ⟨(uPick i).val,by omega⟩
  change image (word (decode 5 (row Words.u i.val))) =
    g (uVar i.val) * image (word (decode 5 (row Words.low (1569+r.val))))
  apply High.attach
  · unfold uVar
    split <;> decide
  · exact h
  exact High.drop_digit r

theorem v_repr (e : between 0 211 vWord) (i : Pivot) :
    image (v i) = g 1 * W (vPick i) := by
  have h := beq_iff_eq.mp (e i.val (Nat.zero_le _) i.isLt)
  let r : Fin 1854 := ⟨(vPick i).val,by omega⟩
  change image (word (decode 5 (row Words.v i.val))) =
    g 1 * image (word (decode 5 (row Words.low (1569+r.val))))
  apply High.attach
  · decide
  · exact h
  exact High.drop_digit r

def Batch {n : ℕ} (a : ℕ → ℕ) (b : Fin n → S) : Prop :=
  ∀ j : Fin n, image (b j) - applyRow (matrix10 a) P j ∈ sector 4

theorem u_batch (b : Leading) (e : between 0 220 uWord) : Batch uRow u := by
  intro j
  rw [u_repr e]
  have a (d : Table) (t : Fin 11) (v : High.Beta.Valid d t)
      (x : uVar j.val = t) (z : uRow j.val = row d (uPick j).val) :
      g (uVar j.val) * W (uPick j) - applyRow (matrix10 uRow) P j ∈ sector 4 := by
    have q (l : T) : (matrix10 uRow : Matrix Size T k) j l = beta d (uPick j) l := by
      simp only [matrix10,beta,mat10,of_apply,z]
    rw [x,eq_row P q]
    exact beta_entry v (uPick j)
  by_cases h : j.val < 54
  · exact a _ _ b.b2 (by rw [uVar,ite_eq_left h]) (by rw [uRow,ite_eq_left h];rfl)
  exact a _ _ b.b1 (by rw [uVar,ite_eq_right h]) (by rw [uRow,ite_eq_right h];rfl)

theorem v_batch (b : Leading) (e : between 0 211 vWord) : Batch vRow v := by
  intro j
  rw [v_repr e]
  exact beta_entry b.b1 (vPick j)

theorem act_batch {n : ℕ} {a : ℕ → ℕ} {b : Fin n → S} {x : Table} {i : Fin 11}
    (e : Batch a b) (r : Rows x i) (j : Fin n) :
    g i * (image ∘ b) j -
      applyRow ((matrix10 a : Matrix (Fin n) T k) * reduced x) H j ∈ U₅ := by
  have b₀ : g i * image (b j) - g i * applyRow (matrix10 a) P j ∈ U₅ := by
    rw [← mul_sub]
    exact (recurrence 2).ge (step_times (e j) i)
  have b₁ := transfer_row U₅ (matrix10 a) (x:=g i) (v:=P) (C:=reduced x) (p:=H) r j
  have z := U₅.add_mem b₀ b₁
  rwa [sub_add_sub_cancel] at z

theorem act_ready {n : ℕ} {a : ℕ → ℕ} {b : Fin n → S} {x : Table} {i : Fin 11}
    {d : ℕ → ℕ} {M : Matrix (Fin n) Size k}
    (e : Batch a b) (r : Rows x i) (valid : rightOK 1569 220 x = true)
    (test : between 0 n (check 220 a x d)) (f : matrix34 d = M) (j : Fin n) :
    g i * (image ∘ b) j - applyRow M H j ∈ U₅ := by
  have v : (matrix10 a : Matrix (Fin n) T k) * reduced x = M :=
    (cert (by decide) valid test).trans f
  rw [← v]
  exact act_batch e r j

theorem ten {n : ℕ} (m : Table) :
    (matrix34 (raw 10 m) : Matrix (Fin n) Size k) = mat10 m := by
  ext i j
  exact congrArg Nat.cast (widen10 _ j.isLt)

theorem twenty_eight (m : Table) :
    (matrix34 (raw 28 m) : Matrix Size Size k) = SymHidden.padded 220 m := by
  ext i j
  exact congrArg Nat.cast (widen28 _ j.isLt)

abbrev Outputs :=
  Raw (m:=211) (n:=9) U₅ (g 0) (g 1) H (image ∘ u) (image ∘ v)
    First.table (SymHidden.padded 220 Data.yu) (under Data.xv) (under Data.yv)

theorem checked {x w : Table} (b : Leading) (left : Rows x 0) (right : Rows w 1)
    (vx : rightOK 1569 220 x = true) (vw : rightOK 1569 220 w = true)
    (un : between 0 220 uWord) (vn : between 0 211 vWord)
    (ux : between 0 220 (xu x)) (uy : between 0 220 (yu w))
    (vx' : between 0 211 (xv x)) (vy : between 0 211 (yv w)) : Outputs :=
  ⟨fifth Words.u,fifth Words.v,
   act_ready (u_batch b un) left vx ux (ten _),
   act_ready (u_batch b un) right vw uy (twenty_eight _),
   act_ready (v_batch b vn) left vx vx' (ten _),
   act_ready (v_batch b vn) right vw vy (ten _)⟩

#print axioms checked
end SP03.SymAffine.Next.P6
end
