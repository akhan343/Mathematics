module
public import FR09.Product
public import FR09.Paley
public import FR09.Circulant
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Prime power and arithmetic progression consequences for the original frame problem. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

theorem field_of_pp {n : ℕ} (h : IsPrimePow n) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = n := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨GaloisField p k, inferInstance, Fintype.ofFinite _,
    by rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']⟩

theorem paley_seed {m : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (X M : Matrix ι ι ℂ),
    Fintype.card ι = 2*m ∧ Conference X ∧ Reverses X M := by
  classical
  obtain ⟨F,f,t,hc⟩ := field_of_pp hp
  obtain ⟨X,M,hX,hM⟩ := paley_pair F (by rw [Nat.odd_iff]; omega)
  exact ⟨Option F, inferInstance, inferInstance, X, M, by rw [Fintype.card_option]; omega, hX,hM⟩

theorem paley_etf {m : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1)) : ExistsETF m := by
  obtain ⟨ι,f,t,X,_,hc,hX,_⟩ := paley_seed hm hp
  exact hX.existsETF (by omega) hc

/-- Two independent finite fields. Neither an existence conjecture nor numerical data are inputs. -/
theorem product_etf {m q : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1))
    (hq : IsPrimePow q) (hc : q % 4 = 3) (hb : 2*m < q) : ExistsETF (m*q) := by
  classical
  obtain ⟨ι,f,t,X,M,hn,hX,hM⟩ := paley_seed hm hp
  obtain ⟨F,g,u,hcard⟩ := field_of_pp hq
  obtain ⟨W,hW⟩ := paley_skew F (hcard.symm ▸ hc)
  rw [← hcard]
  exact multiply hn hX hM hW (by omega) (by omega)

theorem product_etf_double {m q : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1))
    (hq : IsPrimePow q) (hc : q % 4 = 3) (hb : 2*m < q) (k : ℕ) :
    ExistsETF (2^k * (m*q)) :=
  (product_etf hm hp hq hc hb).pow_two_mul (Nat.mul_pos (by omega) (by omega)) k

theorem etf133 : ExistsETF 133 :=
  product_etf (m := 7) (q := 19) (by decide) (by exact (show Nat.Prime 13 by decide).isPrimePow)
    (by exact (show Nat.Prime 19 by decide).isPrimePow) (by decide) (by decide)

theorem etf413 : ExistsETF 413 :=
  product_etf (m := 7) (q := 59) (by decide) (by exact (show Nat.Prime 13 by decide).isPrimePow)
    (by exact (show Nat.Prime 59 by decide).isPrimePow) (by decide) (by decide)

theorem no_power {n p : ℕ} (hp : Nat.Prime p) (hd : p ∣ n) (hnd : ¬p^2 ∣ n) :
    ¬ ∃ x k : ℕ, 2 ≤ k ∧ x^k = n := by
  rintro ⟨x,k,hk,rfl⟩
  exact hnd ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2).trans (Nat.pow_dvd_pow x hk))

theorem no_pp {n p : ℕ} (hp : Nat.Prime p) (hd : p ∣ n) (hnd : ¬p^2 ∣ n) (hl : p < n) :
    ¬ IsPrimePow n := by
  intro h
  obtain ⟨x,k,hx,hk,he⟩ := (isPrimePow_nat_iff n).mp h
  by_cases h1 : k = 1
  · rw [h1,pow_one] at he
    subst x
    rcases (Nat.dvd_prime hx).mp hd with h|h <;> have := hp.one_lt <;> omega
  · exact no_power hp hd hnd ⟨x,k,by omega,he⟩

private theorem residue_test {n p : ℕ} (hp : 0 < p)
    (hr : ∀ x y : Fin p, (x.val*x.val+y.val*y.val) % p ≠ n % p) :
    ¬ ∃ x y : ℕ, x^2 + y^2 = n := by
  rintro ⟨x,y,he⟩
  apply hr ⟨x%p, Nat.mod_lt _ hp⟩ ⟨y%p, Nat.mod_lt _ hp⟩
  rw [← he, pow_two, pow_two]
  simp [Nat.add_mod, Nat.mul_mod]

/-- The numerical filters below describe the scope of the comparison only. -/
def OutsideBasicFamilies (d : ℕ) : Prop :=
  d % 4 = 1 ∧ d % 3 ≠ 0 ∧ ¬ IsPrimePow d ∧ ¬ IsPrimePow (2*d-1) ∧
  (¬ ∃ x k : ℕ, 2 ≤ k ∧ x^k = 2*d-1) ∧
  (¬ ∃ x y : ℕ, x^2 + y^2 = d) ∧ (¬ ∃ x y : ℕ, x^2 + y^2 = 2*d-1)

theorem progression {q : ℕ} (hq : Nat.Prime q) (hr : q % 252 = 59) :
    ExistsETF (7*q) ∧ OutsideBasicFamilies (7*q) := by
  have h7 : 7*q % 49 = 21 := by omega
  have h3 : (2*(7*q)-1) % 9 = 6 := by omega
  have hd7 : ¬ 7^2 ∣ 7*q := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hd3 : ¬ 3^2 ∣ 2*(7*q)-1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hd : 3 ∣ 2*(7*q)-1 := by omega
  refine ⟨product_etf (by decide) (show Nat.Prime 13 by decide).isPrimePow
    hq.isPrimePow (by omega) (by omega), by omega, by omega,
    no_pp (by decide : Nat.Prime 7) (dvd_mul_right _ _) hd7 (by omega),
    no_pp (by decide : Nat.Prime 3) hd hd3 (by omega), no_power (by decide) hd hd3, ?_, ?_⟩
  · apply residue_test (p := 49) (by omega)
    rw [h7]
    decide +kernel
  · apply residue_test (p := 9) (by omega)
    rw [h3]
    decide +kernel

theorem unbounded_products (n : ℕ) :
    ∃ d > n, ExistsETF d ∧ OutsideBasicFamilies d := by
  obtain ⟨q,hq,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq n
    (by decide : 252 ≠ 0) (by decide : Nat.Coprime 59 252)
  exact ⟨7*q, by omega, progression hp hr⟩

end FR09
