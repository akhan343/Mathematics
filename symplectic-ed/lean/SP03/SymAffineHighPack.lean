module
public import SP03.SymAffineHighNormalize

/-! Operations on rows of at most ten-bit field representatives in
34-bit lanes. The bounds also control the bit length of a packed row. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open SymHidden (F)
set_option maxHeartbeats 1800000

structure Good (n w : ℕ) : Prop where
  packed : w = pack n (lane w)
  bound : ∀ j<n, lane w j ≤ 1023

def mix (n s u v : ℕ) := norm n (u+s*v)
def part (start n w : ℕ) := extract n 0 34 (w >>> (34*start))
def glue (n u v : ℕ) := u + (v <<< (34*n))

variable {n m w v : ℕ} {f : ℕ → ℕ}

theorem good_valid (h : valid n 1023 w = true) : Good n w :=
  let a := valid_ok h (by decide)
  ⟨a.1,a.2⟩

theorem good_pack (h : ∀ i<n, f i ≤ 1023) : Good n (pack n f) := by
  have b : ∀ i<n, f i < base := fun i hi => (h i hi).trans_lt (by decide)
  exact ⟨pack_eq fun _ hi => (lane_pack b hi).symm,fun i hi => (lane_pack b hi).symm ▸ h i hi⟩

theorem good_zero (n : ℕ) : Good n 0 := by
  rw [← pack_zero n]
  exact good_pack (by intros; decide)

theorem normalize (h : ∀ i<n, f i < base) :
    Good n (norm n (pack n f)) ∧
      ∀ i<n, (lane (norm n (pack n f)) i : F) = (f i : F) := by
  rw [norm_ok h]
  have b (i : ℕ) (_ : i<n) : f i % 1009 ≤ 1023 := by omega
  refine ⟨good_pack b,fun i hi => ?_⟩
  rw [lane_pack (f:=fun j => f j % 1009) (fun j u => (b j u).trans_lt (by decide)) hi,
    ZMod.natCast_mod]

theorem mix_ok (a : Good n w) (b : Good n v) {s : ℕ} (hs : s ≤ 16000) :
    Good n (mix n s w v) ∧
      ∀ i<n, (lane (mix n s w v) i : F) = lane w i + (s:F) * lane v i := by
  have e : w+s*v = pack n (fun i => lane w i + s*lane v i) :=
    (congrArg₂ (fun u v => u+s*v) a.packed b.packed).trans (pack_add _ _ _ _)
  have t (i : ℕ) (hi : i<n) : lane w i + s*lane v i < base :=
    (Nat.add_le_add (a.bound i hi) (Nat.mul_le_mul hs (b.bound i hi))).trans_lt (by decide)
  simp only [mix,e]
  simpa only [Nat.cast_add,Nat.cast_mul] using normalize t

theorem lane_shift (w i j : ℕ) : lane (w >>> (34*i)) j = lane w (i+j) := by
  rw [lane,lane,Nat.mul_add,Nat.shiftRight_add]

theorem part_eq (start n w : ℕ) : part start n w = pack n (fun i => lane w (start+i)) := by
  rw [part,extract_ok (by decide : 0+34≤34)]
  apply pack_eq
  intro i _
  rw [pow_zero,Nat.div_one,lane_shift]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0<base))

theorem part_ok (a : Good m w) {start : ℕ} (h : start+n ≤ m) :
    Good n (part start n w) ∧ ∀ i<n, lane (part start n w) i = lane w (start+i) := by
  rw [part_eq]
  have t (i : ℕ) (hi : i<n) := a.bound (start+i) (by omega)
  exact ⟨good_pack t, fun i hi => lane_pack (f:=fun j => lane w (start+j))
    (fun j u => (t j u).trans_lt (by decide)) hi⟩

theorem glue_eq (m n : ℕ) (f g : ℕ → ℕ) :
    glue m (pack m f) (pack n g) =
      pack (m+n) (fun i => if i<m then f i else g (i-m)) := by
  simp only [glue,Nat.shiftLeft_eq,pow_mul]
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    rw [Nat.succ_add,pack,pack]
    simp only [Nat.zero_lt_succ,ite_true,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    rw [← ih (fun i => f (i+1)),pow_succ]
    change f 0 + base * _ + _ * (_ * base) = f 0 + base * (_ + _ * _)
    rw [Nat.add_assoc,Nat.left_distrib,Nat.mul_comm base (_ * _),Nat.mul_assoc]

theorem glue_ok (a : Good m w) (b : Good n v) :
    Good (m+n) (glue m w v) ∧
      ∀ i<m+n, lane (glue m w v) i = if i<m then lane w i else lane v (i-m) := by
  have e := (congrArg₂ (glue m) a.packed b.packed).trans (glue_eq m n _ _)
  rw [e]
  let f (i : ℕ) := if i<m then lane w i else lane v (i-m)
  have t (i : ℕ) (hi : i<m+n) : f i ≤ 1023 := by
    unfold f
    split
    · exact a.bound _ (by omega)
    exact b.bound _ (by omega)
  exact ⟨good_pack t,fun i hi => lane_pack (f:=f) (fun j u => (t j u).trans_lt (by decide)) hi⟩

#print axioms mix_ok
#print axioms part_ok
#print axioms glue_ok
end SP03.SymAffine.High.Dense
end
