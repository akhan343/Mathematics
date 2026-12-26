module
public import SP03.SymAffineHighPack

/-! Packed linear combinations in an arbitrary module. Row operations
preserve the represented vector independently of any linear independence
of the chosen spanning family. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open SymHidden (F)
set_option maxHeartbeats 1400000

def times : ℕ → List ℕ → ℕ
  | _, [] => 0
  | w, x::xs => w%base * x + times (w >>> 34) xs

def product (m w : ℕ) (b : List ℕ) := norm m (times w b)
def raw (k w : ℕ) (b : List ℕ) (j : ℕ) :=
  ∑ i : Fin k, lane w i.val * lane (index b i.val) j

structure Table (k m : ℕ) (b : List ℕ) : Prop where
  length : b.length = k
  good : ∀ i<k, Good m (index b i)

variable {n k m w v : ℕ} {b : List ℕ}

theorem table {a : Array ℕ} (h : rightOK k m a = true) : Table k m a.toList := by
  rw [rightOK,Bool.and_eq_true,beq_iff_eq] at h
  have len : a.toList.length = k := by rw [Array.length_toList,h.1]
  refine ⟨len,fun i hi => ?_⟩
  have t : i<a.toList.length := len.symm ▸ hi
  rw [index,getElem?_pos a.toList i t,Option.getD_some]
  exact good_valid (List.all_eq_true.mp h.2 _ (List.getElem_mem t))

theorem index_toList (a : Array ℕ) (i : ℕ) : index a.toList i = SymHidden.row a i := by
  simp [index,SymHidden.row]

theorem slice_table (h : Table k m b) {start : ℕ} (s : start+n ≤ k) :
    Table n m ((b.drop start).take n) ∧
      ∀ i<n, index ((b.drop start).take n) i = index b (start+i) := by
  have a (i : ℕ) (hi : i<n) : index ((b.drop start).take n) i = index b (start+i) := by
    simp [index,hi]
  exact ⟨⟨by simp [h.length]; omega,fun i hi => by rw [a i hi]; exact h.good _ (by omega)⟩,a⟩

theorem times_ok (h : Table k m b) (w : ℕ) : times w b = pack m (raw k w b) := by
  induction b generalizing k w with
  | nil =>
    have z : k = 0 := h.length.symm
    rw [z,times,show raw 0 w [] = fun _ => 0 by funext j; simp [raw],pack_zero]
  | cons x xs ih =>
    obtain ⟨len,g⟩ := h
    cases k with
    | zero => simp at len
    | succ k =>
      have hs : Table k m xs :=
        ⟨by simpa using len, fun i hi => g (i+1) (by omega)⟩
      have e : Good m x := g 0 (by omega)
      rw [times,ih hs,add_comm]
      conv => lhs; rhs; rhs; rw [e.packed]
      rw [pack_add]
      apply congrArg (pack m)
      funext j
      rw [raw,raw,Fin.sum_univ_succ,add_comm]
      simp only [Fin.val_succ,lane_next]
      rfl

theorem product_ok (h : Table k m b) (a : Good k w) (s : k ≤ 16000) :
    Good m (product m w b) ∧ ∀ j<m, (lane (product m w b) j : F) = raw k w b j := by
  rw [product,times_ok h]
  apply normalize
  intro j hj
  have g : raw k w b j ≤ ∑ _ : Fin k, 1023 * 1023 := by
    exact Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul (a.bound _ i.isLt) ((h.good _ i.isLt).bound _ hj)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at g
  change _ < 17179869184
  omega

variable {A : Type} [AddCommMonoid A] [Module F A]

def eval (n w : ℕ) (v : ℕ → A) := ∑ i : Fin n, (lane w i.val : F) • v i.val

theorem eval_congr {f g : ℕ → A} (hw : ∀ i<n, lane w i = lane v i)
    (hx : ∀ i<n, f i = g i) : eval n w f = eval n v g :=
  Finset.sum_congr rfl fun i _ => by rw [hw _ i.isLt,hx _ i.isLt]

theorem eval_zero (n : ℕ) (f : ℕ → A) : eval n 0 f = 0 := by simp [eval,lane]

theorem eval_unit (f : ℕ → A) {i : ℕ} (h : i<n) : eval n (unit i) f = f i := by
  let t : Fin n := ⟨i,h⟩
  have e (j : Fin n) : (lane (unit i) j.val : F) = if t=j then 1 else 0 :=
    congrArg (fun M => M t j) (identity (n:=n))
  simp [eval,e,ite_smul,t]

theorem eval_mix (a : Good n w) (b : Good n v) {s : ℕ} (hs : s ≤ 16000) (f : ℕ → A) :
    eval n (mix n s w v) f = eval n w f + (s:F) • eval n v f := by
  rw [eval,eval,eval,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(mix_ok a b hs).2 _ i.isLt,add_smul,mul_smul]

theorem split_eval (m n w : ℕ) (f : ℕ → A) : eval (m+n) w f =
    eval m w f + eval n (w >>> (34*m)) (fun i => f (m+i)) := by
  rw [eval,eval,eval,Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,lane_shift]

theorem eval_glue (a : Good m w) (b : Good n v) (f : ℕ → A) :
    eval (m+n) (glue m w v) f = eval m w f + eval n v (fun i => f (m+i)) := by
  rw [split_eval]
  apply congrArg₂ (·+·)
  · refine eval_congr (fun i hi => ?_) fun _ _ => rfl
    rw [(glue_ok a b).2 i (by omega),ite_eq_left hi]
  refine eval_congr (fun i hi => ?_) fun _ _ => rfl
  rw [lane_shift,(glue_ok a b).2 _ (by omega),ite_eq_right (by omega : ¬m+i<m),
    Nat.add_sub_cancel_left]

theorem eval_product (h : Table k m b) (a : Good k w) (s : k ≤ 16000) (f : ℕ → A) :
    eval m (product m w b) f = eval k w (fun j => eval m (index b j) f) := by
  simp only [eval,Finset.smul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [(product_ok h a s).2 _ j.isLt]
  simp only [raw,Nat.cast_sum,Nat.cast_mul,Finset.sum_smul,mul_smul]

#print axioms eval_product
end SP03.SymAffine.High.Dense
end
