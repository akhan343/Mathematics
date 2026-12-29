module

public import TR31.WordDirect

/-!
# Linear-time checks for sorted replacement coordinates

Adjacent interval boundaries must be monotone. Every column is checked
once against the interval containing its replacement coordinate.
-/

@[expose] public section
namespace TR31.Word
open TR31.Small

def checkIntervals (d : T) (n m : ℕ) : Bool :=
  allN (fun e => Nat.ble (Direct.start d e) (Direct.start d (Nat.add e 1)) &&
    Nat.ble (Direct.start d (Nat.add e 1)) m) n &&
  allN (fun j =>
    let e := Direct.digit d.cols (Nat.add (Nat.mul 3 j) 1)
    Nat.blt e n && Nat.ble (Direct.start d e) j &&
      Nat.blt j (Direct.start d (Nat.add e 1))) m

theorem intervals_sound (d : T) {n m : ℕ} (h : checkIntervals d n m = true) :
    ordered d n m := by
  simp only [checkIntervals,Bool.and_eq_true,allN_iff,Nat.ble_eq,Nat.blt_eq] at h
  change (∀ e : Fin n, start d e ≤ start d (e.val+1) ∧ start d (e.val+1) ≤ m) ∧
    ∀ j : Fin m, (coord d j < n ∧ start d (coord d j) ≤ j.val) ∧
      j.val < start d (coord d j+1) at h
  have mono {a b : ℕ} (ha : a ≤ b) (hb : b ≤ n) : start d a ≤ start d b := by
    induction b with
    | zero => simp [show a = 0 by omega]
    | succ b ih =>
      by_cases hh : a = b+1
      · rw [hh]
      · exact (ih (by omega) (by omega)).trans (h.1 ⟨b,hb⟩).1
  intro e
  refine ⟨(h.1 e).2, fun j => ?_⟩
  obtain ⟨⟨hn,hlo⟩,hhi⟩ := h.2 j
  constructor
  · intro hc
    rw [hc] at hlo hhi
    exact ⟨hlo,hhi⟩
  · rintro ⟨h₁,h₂⟩
    rcases lt_trichotomy (coord d j) e.val with hlt | heq | hgt
    · exact False.elim (not_lt_of_ge ((mono hlt e.isLt.le).trans h₁) hhi)
    · exact heq
    · exact False.elim (not_lt_of_ge ((mono hgt hn.le).trans hlo) h₂)

def checkRows (d : T) (n m : ℕ) : Bool :=
  allN (fun i =>
    let a := Direct.digit d.rows (Nat.mul 3 i)
    let b := Direct.digit d.rows (Nat.add (Nat.mul 3 i) 1)
    let c := Direct.digit d.rows (Nat.add (Nat.mul 3 i) 2)
    Nat.blt a b && Nat.blt b c && Nat.blt c n) m

theorem rows_sound (d : T) {n m : ℕ} (h : checkRows d n m = true) :
    ∀ i : Fin m, StrictMono (row d i) ∧ ∀ l, row d i l < n := by
  simp only [checkRows,allN_iff,Bool.and_eq_true,Nat.blt_eq] at h
  intro i
  have hh : (row d i 0 < row d i 1 ∧ row d i 1 < row d i 2) ∧ row d i 2 < n := h i
  constructor
  · rw [Fin.strictMono_iff_lt_succ]
    intro t
    fin_cases t
    · exact hh.1.1
    · exact hh.1.2
  · intro l
    fin_cases l
    · exact hh.1.1.trans (hh.1.2.trans hh.2)
    · exact hh.1.2.trans hh.2
    · exact hh.2

end TR31.Word
