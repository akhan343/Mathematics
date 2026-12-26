module
public import SP03.SymPowerMove

/-! Summing the shifted words and checking their coefficients. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Shift
variable {K : Type} [CommSemiring K]
def value (f : ℕ → K) (N x : ℕ) := ∑ j ∈ Finset.range N, f j * digit x j

theorem value_add {x y N : ℕ} (f : ℕ → K)
    (h : ∀ j < N, digit x j + digit y j < base) :
    value f N (x+y) = value f N x + value f N y := by
  rw [value,value,value,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [add_of_small h j (Finset.mem_range.mp hj),Nat.cast_add,mul_add]

theorem value_total (f : ℕ → K) {w : ℕ → ℕ} {n N : ℕ} (hn : n ≤ 10)
    (h : ∀ k < n, ∀ j < N, digit (w k) j ≤ 1024) :
    (∀ j < N, digit (total w n) j ≤ n*1024) ∧
      value f N (total w n) = ∑ i : Fin n, value f N (w i.val) := by
  induction n with
  | zero => simp [total,value,digit]
  | succ n ih =>
    obtain ⟨b,e⟩ := ih (by omega) (fun k hk => h _ (by omega))
    have a (j : ℕ) (hj : j < N) : digit (total w n) j + digit (w n) j ≤ (n+1)*1024 := by
      have := b j hj
      have := h n (by omega) j hj
      omega
    have g (j : ℕ) (hj : j < N) := (a j hj).trans_lt (show (n+1)*1024 < base by
      unfold base; omega)
    rw [total,value_add f g,e,Fin.sum_univ_castSucc]
    exact ⟨fun j hj => (add_of_small g _ hj).le.trans (a j hj),rfl⟩

theorem unit_digit (i j : ℕ) : digit (put 1 i) j = if i=j then 1 else 0 := by
  rw [put,SymCubic.digit_pow]

theorem value_unit (f : ℕ → K) {i N : ℕ} (hi : i < N) :
    value f N (put 1 i) = f i := by
  simp [value,unit_digit,mul_ite,hi]

theorem bonus_small (t : Chart) (u j : ℕ) : digit (bonus t u) j ≤ 1 := by
  by_cases h : u=429
  · subst u; simp [bonus,unit_digit]; split <;> decide
  by_cases k : u=350
  · subst u; simp [bonus,unit_digit]; split <;> decide
  simp [bonus,h,k,digit]

theorem bonus_value (f : ℕ → K) {t : Chart} {m : Maps} (h : Sound m t) (u : ℕ) :
    value (fun j => f (t.L.sig j)) t.count (bonus t u) =
      (if u=429 then f (10*mark 1) else 0) + (if u=350 then f (1+4*mark 2) else 0) := by
  by_cases a : u=429
  · subst u
    simp only [bonus,ite_true,show ¬(429:ℕ)=350 by decide,ite_false,add_zero]
    rw [value_unit _ h.headX.1,h.headX.2]
  by_cases b : u=350
  · subst u
    simp only [bonus,ite_true,show ¬(350:ℕ)=429 by decide,ite_false,zero_add]
    rw [value_unit _ h.headY.1,h.headY.2]
  simp [value,bonus,a,b,digit]

theorem digit_ones (N j : ℕ) (hj : j<N) : digit (ones N * 15) j = 15 := by
  rw [ones,width,geom,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]
  have eq (n : ℕ) : pack n (fun _ => 1)*15 = pack n (fun _ => 15) := by
    induction n with
    | zero => simp [pack]
    | succ n ih => rw [pack,pack,Nat.add_mul,one_mul,mul_assoc,ih]
  rw [eq,SymBoundary.digit_pack (fun _ _ => by decide) hj]

theorem div_exact {x N : ℕ} (b : (x &&& (ones N * 15)) = x) :
    ∀ j < N, digit (1009*x) j = 1009*digit x j := by
  have lim (j : ℕ) (hj : j<N) : digit x j ≤ 15 := by
    calc
      digit x j = digit (x &&& (ones N * 15)) j := congrArg (fun y => digit y j) b.symm
      _ = digit x j &&& digit (ones N * 15) j := by
        rw [digit,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
        rfl
      _ ≤ digit (ones N * 15) j := Nat.and_le_right
      _ = 15 := digit_ones _ _ hj
  suffices ∀ n ≤ 1009, ∀ j < N, digit (n*x) j = n*digit x j from this 1009 le_rfl
  intro n
  induction n with
  | zero => simp [digit]
  | succ n ih =>
    intro hn j hj
    have r := ih (by omega)
    rw [Nat.succ_mul,add_of_small (n:=N) (fun i hi => by
      rw [r i hi]
      have s := Nat.mul_le_mul (show n ≤ 1009 by omega) (lim i hi)
      have := lim i hi
      unfold base
      omega) j hj,r j hj,Nat.succ_mul]

theorem finish_zero {d : Data} {t : Chart} {m : Maps} {u : ℕ}
    (f : ℕ → K) (char : (1009:K) = 0)
    (skip : ∀ s, Data.skip s = true → f s = 0)
    (h : Sound m t) (ok : finish m d t u = true) :
    value (fun j => f (t.L.sig j)) t.count (collected m d u + bonus t u) = 0 := by
  let w := collected m d u + bonus t u
  simp only [finish,Bool.and_eq_true,beq_iff_eq] at ok
  apply Finset.sum_eq_zero
  intro j hj
  have e := Finset.mem_range.mp hj
  rcases Bool.or_eq_true_iff.mp (each h.clears j e) with z|z
  · dsimp only
    rw [skip _ z,zero_mul]
  have mask : digit (w &&& m.keep) j = digit w j := by
    rw [digit,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
    change digit w j &&& digit m.keep j = _
    rw [beq_iff_eq.mp z,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have eq := div_exact ok.1 j e
  rw [← ok.2,mask] at eq
  change f (t.L.sig j) * (digit w j : K) = 0
  rw [eq,Nat.cast_mul,Nat.cast_ofNat,char,zero_mul,mul_zero]

theorem transfer {d : Data} {t : Chart} {m : Maps} {u : ℕ}
    (f : ℕ → K) (char : (1009:K) = 0)
    (skip : ∀ s, Data.skip s = true → f s = 0)
    (h : Sound m t) (ok : finish m d t u = true)
    (small : ∀ i < 10, SymPower.small (d.side i u) = true) :
    (∑ i : Fin 10, ∑ w : Fin lanes, f (t.L.key w.val i.val) * digit (d.side i.val u) w.val) +
    ((if u=429 then f (10*mark 1) else 0) + (if u=350 then f (1+4*mark 2) else 0)) = 0 := by
  have ev (i : ℕ) (hi : i<10) := move_ok f (each h.fits _ hi)
    (small_ok (small i hi))
  let g := fun j => f (t.L.sig j)
  have X := value_total g (w:=fun i => m.shift i (d.side i u)) (N:=t.count) (n:=10)
    le_rfl (fun i hi => (ev i hi).2.1)
  have endEq := finish_zero f char skip h ok
  have bd (j : ℕ) (hj : j < t.count) :
      digit (collected m d u) j + digit (bonus t u) j < base :=
    (Nat.add_le_add (X.1 j hj) (bonus_small t u j)).trans_lt (by decide)
  rw [value_add _ bd,collected,bonus_value f h] at endEq
  dsimp only [g] at X
  rw [X.2] at endEq
  convert endEq using 2
  apply Finset.sum_congr rfl
  intro i _
  have y := (ev _ i.isLt).2.2
  simp only [Nat.zero_add,Nat.sub_zero] at y
  rw [Fin.sum_univ_eq_sum_range (fun j => f (t.L.key j i.val) * (digit (d.side i.val u) j : K))]
  exact y.symm

#print axioms transfer
end Shift
end SP03.SymPower
end
