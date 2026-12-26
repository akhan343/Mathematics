module
public import SP03.SymPowerBasis

/-! Evaluation of the four-bit exponent vectors used as monomial keys. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open SymBoundary SymBoundary.Tail MvPolynomial
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps

theorem nibble_eq (x j : ℕ) : nibble x j = x / 16^j % 16 := by
  rw [nibble,Nat.shiftRight_eq_div_pow,pow_mul,show 2^4=(16:ℕ) by decide]

theorem nibble_next (x j : ℕ) : nibble x (j+1) = nibble (x >>> 4) j := by
  rw [nibble,nibble,show 4*(j+1)=4+4*j by omega,Nat.shiftRight_add]

theorem nibble_add {x y n : ℕ} (h : ∀ j < n, nibble x j + nibble y j < 16) :
    ∀ j < n, nibble (x+y) j = nibble x j + nibble y j := by
  intro j hj
  induction j generalizing x y n with
  | zero =>
    rw [nibble_eq,pow_zero,Nat.div_one]
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show x%16+y%16<16 from h 0 hj)]
    rfl
  | succ j ih =>
    have l : x%16+y%16<16 := h 0 (by omega)
    have a : (x+y) >>> 4 = (x >>> 4) + (y >>> 4) := by
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.add_div (by decide : 0 < 2^4)]
      simpa using l
    rw [nibble_next,a,nibble_next,nibble_next]
    apply ih (n:=n-1) _ (by omega)
    intro i hi
    rw [← nibble_next,← nibble_next]
    exact h _ (by omega)

theorem nibble_pure (i j : ℕ) {k : ℕ} (hk : k < 16) :
    nibble (k*mark i) j = if i=j then k else 0 := by
  rw [nibble_eq,mark,Nat.shiftLeft_eq,one_mul,pow_mul]
  change k*16^i / 16^j % 16 = _
  rcases lt_trichotomy i j with lt|rfl|gt
  · rw [ite_eq_right lt.ne,Nat.div_eq_of_lt, Nat.zero_mod]
    calc
      _ < 16 * 16^i := Nat.mul_lt_mul_of_pos_right hk (by positivity)
      _ = 16^(i+1) := (pow_succ' _ _).symm
      _ ≤ 16^j := Nat.pow_le_pow_right (by decide) lt
  · rw [ite_eq_left rfl,Nat.mul_div_cancel _ (by positivity),Nat.mod_eq_of_lt hk]
  · rw [ite_eq_right gt.ne',← Nat.mod_mul_right_div_self,← pow_succ,
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ gt) _),Nat.zero_div]

theorem nibble_mark (i j : ℕ) : nibble (mark i) j ≤ 1 := by
  have a := nibble_pure i j (k:=1) (by decide)
  rw [one_mul] at a
  rw [a]
  split <;> decide

theorem nibble_pair (i j : ℕ) : nibble (pairMark i) j ≤ 2 := by
  unfold pairMark
  have s (k : ℕ) : nibble (mark (i / 32 % 32)) k + nibble (mark (i % 32)) k ≤ 2 :=
    Nat.add_le_add (nibble_mark _ _) (nibble_mark _ _)
  rw [nibble_add (fun k _ => (s k).trans_lt (by decide)) j (Nat.lt_succ_self j)]
  exact s j

variable {K : Type} [Field K]

def val (g : Letter → K) (s : ℕ) : K := ∏ i : Letter, g i ^ nibble s i.val

theorem val_plus (g : Letter → K) {x y : ℕ}
    (h : ∀ j < 32, nibble x j + nibble y j < 16) :
    val g (x+y) = val g x * val g y := by
  rw [val,val,val,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [nibble_add h _ i.isLt,pow_add]

theorem val_pure (g : Letter → K) (i : Letter) {k : ℕ} (hk : k < 16) :
    val g (k*mark i.val) = (g i)^k := by
  unfold val
  simp only [nibble_pure _ _ hk,Fin.val_inj,ite_true,pow_ite,pow_zero,
    Finset.prod_ite_eq,Finset.mem_univ]

theorem val_mark (g : Letter → K) (i : Letter) : val g (mark i.val) = g i := by
  simpa using val_pure g i (k:=1) (by decide)

theorem val_pair (g : Letter → K) (i : Col) :
    val g (pairMark (row Tables.cols i.val)) =
    g (pair Tables.cols i).1 * g (pair Tables.cols i).2 := by
  unfold pairMark
  rw [val_plus g (fun j _ => (Nat.add_le_add (nibble_mark _ _) (nibble_mark _ _)).trans_lt
      (by decide))]
  exact congrArg₂ (· * ·) (val_mark g (pair Tables.cols i).1) (val_mark g (pair Tables.cols i).2)

def axis (i : Fin 10) : Letter := ⟨letter i.val, by unfold letter; split_ifs <;> omega⟩

theorem axis_pos (i : Fin 10) : axis i ≠ 0 := by
  have : 0 < (axis i).val := by unfold axis letter; split_ifs <;> simp_all
  exact fun h => by rw [h] at this; exact absurd this (by decide)

variable {t : Chart} {u : Index}

theorem val_side (h : Form t u) (g : Letter → K) (i : Fin 10) (k : Fin 430) :
    val g (mark (letter i.val) + t.triples k.val) = g (axis i) * val g (t.triples k.val) := by
  have z := each h.triples _ k.isLt
  rw [val_plus g (fun j hj => (Nat.add_le_add (nibble_mark _ _)
    (of_decide_eq_true (each z j hj))).trans_lt (by decide))]
  rw [← val_mark g (axis i)]
  rfl

theorem val_key (h : Form t u) (g : Letter → K) (w : Fin lanes) (i : Fin 10) :
    val g (t.L.key w.val i.val) = val g (Bank.fetch t.shifts w.val) * g (axis i) := by
  have z := each h.shifts _ w.isLt
  unfold Chart.L
  dsimp only
  rw [val_plus g (fun j hj => (Nat.add_le_add (of_decide_eq_true (each z j hj))
    (nibble_mark _ _)).trans_lt (by decide))]
  rw [← val_mark g (axis i)]
  rfl

theorem val_skip (g : Letter → K) (z : g 0 = 0 ∨ g 1 = 0)
    (s : ℕ) (skip : Data.skip s = true) : val g s = 0 := by
  have a := of_decide_eq_true skip
  rcases z with z|z
  · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Letter)) (by
      rw [z,zero_pow (show nibble s (0 : Letter).val ≠ 0 from a.1)])
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : Letter)) (by
    rw [z,zero_pow (show nibble s (1 : Letter).val ≠ 0 from a.2)])

#print axioms val_key
end SP03.SymPower
end
