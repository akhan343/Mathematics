module
public import SP03.SymBoundaryCheck

/-! Soundness of rectangular elimination over the prime field. The digit
bound depends on the inner dimension, independently of the row length. -/
@[expose] public section
namespace SP03.SymBoundary
open SymHidden
set_option maxHeartbeats 1200000

theorem digit_pack {n j : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base) (hj : j < n) :
    digit (pack n f) j = f j := by
  induction n generalizing j f with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [pack]
      change (_ + base * _) % base = _
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ j =>
      rw [digit_next,pack,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide : 0<base),
        Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (f:=fun l => f (l+1)) (fun l _ => h _ (by omega)) (by omega)

theorem rectangular {n k j : ℕ} (small : k < 256) (w : ℕ) (b : Array ℕ)
    (h : ∀ i < k, fits n (row b i) = true) (hj : j < n) :
    (digit (contract k w b) j : F) =
      ∑ i : Fin k, (read w i.val : F) * (digit (row b i.val) j : F) := by
  have bd (l : ℕ) (hl : l < n) : dot k w b l < base := by
    have g : dot k w b l ≤ ∑ _ : Fin k, 1024 * 1024 := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0 < 1024)).le
        ((fits_ok (h i.val i.isLt)).2 l hl).le
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at g
    exact g.trans_lt (Nat.mul_lt_mul_of_pos_right small (by decide : 0 < 1024*1024))
  rw [contract_ok n k _ b h,digit_pack bd hj]
  simp only [dot,Nat.cast_sum,Nat.cast_mul]

def weight (m : Array ℕ) (i : Fin 128) (r : Fin 162) : F := read (row m i.val) r.val
def entry (G : Array ℕ) (r : Fin 162) (j : Fin 528) : F := digit (row G r.val) j.val
def rest (m : Array ℕ) (i : Fin 128) (j : Fin 400) : F := read (row m i.val) j.val

theorem product {extra : ℕ} {G m s : Array ℕ} (h : ∀ i < 162, fits 528 (row G i) = true)
    (e : between 0 128 (reduceTest extra G m s)) (i : Fin 128) :
    (∀ r : Fin 162, r.val = extra → weight m i r = 0) ∧
    (∀ j : Fin 128, (∑ r, weight m i r * entry G r (Fin.castAdd 400 j)) =
        if i=j then 1 else 0) ∧
    (∀ j : Fin 400, (∑ r, weight m i r * entry G r (Fin.natAdd 128 j)) = rest s i j) := by
  have t := e i.val (Nat.zero_le _) i.isLt
  simp only [reduceTest,Bool.and_eq_true,beq_iff_eq] at t
  refine ⟨fun r hr => by rw [weight,hr,t.1.1,Nat.cast_zero],?_,?_⟩
  · intro j
    have eq := beq_iff_eq.mp (each t.1.2 _ j.isLt)
    have c := rectangular (by decide : 162 < 256) (row m i.val) G h
      (show j.val < 528 by omega)
    unfold weight entry
    rw [Fin.val_castAdd,← c,← ZMod.natCast_mod,eq]
    by_cases h : i=j <;> simp [Fin.val_inj,h]
  · intro j
    have eq := beq_iff_eq.mp (each t.2 _ j.isLt)
    have c := rectangular (by decide : 162 < 256) (row m i.val) G h
      (show 128+j.val < 528 by omega)
    unfold weight entry
    rw [Fin.val_natAdd,← c,← ZMod.natCast_mod,eq]
    rfl

#print axioms product
end SP03.SymBoundary
end
