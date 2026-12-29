module
public import FR09.Endpoint
public import FR09.Odd
public import FR09.DesignIndex

/-! A kernel-reducible catalogue. Its validity theorem accepts arbitrary inputs,
including the external generator's choice of which dimensions to include. -/
@[expose] public section
namespace FR09.Census

def primeTest (p : ℕ) : Bool :=
  let b := if p < 9 then 2 else if p < 25 then 4 else
    if p < 289 then 16 else 127
  decide (2 ≤ p) && decide (p < (b+1)*(b+1)) && Nat.gcd p b.factorial == 1

theorem primeTest_sound {p : ℕ} (hp : primeTest p) : Nat.Prime p := by
  unfold primeTest at hp
  generalize (if p < 9 then 2 else if p < 25 then 4 else
    if p < 289 then 16 else 127 : ℕ) = b at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1.1, ?_⟩
  intro m h2 hm hd
  have hb : m ≤ b := Nat.le_of_lt_succ (lt_of_le_of_lt hm (Nat.sqrt_lt.mpr hp.1.2))
  have he := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hb)
  rw [hp.2] at he
  have := Nat.eq_one_of_dvd_one he
  omega

def pp (p k n : ℕ) : Bool :=
  primeTest p && decide (0 < k) && (p ^ k == n)

theorem pp_sound {p k n : ℕ} (h : pp p k n) : IsPrimePow n := by
  simp only [pp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (isPrimePow_nat_iff n).mpr ⟨p, k, primeTest_sound h.1.1, h.1.2, h.2⟩

inductive Skew where
  | pal (p k : ℕ)
  | known
  | dbl (s : Skew)

def Skew.ok : Skew → ℕ → Bool
  | .pal p k, q => pp p k q && q % 4 == 3
  | .known, q => decide (q ∈ Bits.knownSkew)
  | .dbl s, q => q % 2 == 1 && s.ok (q/2)

theorem Skew.sound (s : Skew) (q : ℕ) (h : s.ok q) : HasSkew q := by
  induction s generalizing q <;>
    simp only [Skew.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  case pal => exact skew_pp (pp_sound h.1) h.2
  case known => exact Bits.knownSkew_sound q h
  case dbl s ih =>
    have hx := (ih _ h.2).double
    rwa [show 2*(q/2)+1=q by omega] at hx

inductive Route where
  | known
  | ext (s : Skew)
  | prod (m p k q : ℕ) (s : Skew)
  | pal (p k : ℕ)
  | odd (p k : ℕ)
  | mul (m p k q r j : ℕ)
  | endpt (m p k : ℕ) (sub : Route)
  | dbl (sub : Route)

def Route.ok : Route → ℕ → Bool
  | .known, d => decide (d ∈ Bits.knownDim)
  | .ext s, d => decide (3 ≤ d) && s.ok d
  | .prod m p k q s, d => decide (2 ≤ m) && pp p k (2*m-1) &&
      s.ok q && decide (2*m < q) && m*q == d
  | .pal p k, d => decide (2 ≤ d) && pp p k (2*d-1)
  | .odd p k, d => d % 2 == 1 && pp p k d
  | .mul m p k q r j, d => decide (2 ≤ m) && pp p k (2*m-1) &&
      pp r j q && q % 4 == 3 && decide (2*m < q) && m*q == d
  | .endpt m p k sub, d => decide (2 ≤ m) && pp p k (2*m-1) &&
      sub.ok (m+1) && m*(2*m+1) == d
  | .dbl sub, d => decide (2 ≤ d) && d % 2 == 0 && sub.ok (d/2)

theorem Route.sound (r : Route) (d : ℕ) (h : r.ok d) : ExistsETF d := by
  induction r generalizing d <;>
    simp only [Route.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  case known => exact Bits.knownDim_sound d h
  case ext s => exact (s.sound d h.2).odd_etf h.1
  case prod m p k q s =>
    obtain ⟨⟨⟨⟨hm,hp⟩,hq⟩,hb⟩,rfl⟩ := h
    exact (s.sound q hq).product hm (pp_sound hp) hb
  case pal => exact paley_etf h.1 (pp_sound h.2)
  case odd => exact odd_prime_power (pp_sound h.2) (Nat.odd_iff.mpr h.1)
  case mul =>
    obtain ⟨⟨⟨⟨⟨hm,hp⟩,hq⟩,hc⟩,hb⟩,rfl⟩ := h
    exact product_etf hm (pp_sound hp) (pp_sound hq) hc hb
  case endpt m p k s ih =>
    obtain ⟨⟨⟨hm,hp⟩,hs⟩,rfl⟩ := h
    exact endpoint_etf hm (pp_sound hp) (ih (m+1) hs)
  case dbl s ih =>
    have := (ih (d/2) h.2).double (by omega)
    rwa [show 2*(d/2)=d by omega] at this

inductive Batch where
  | row (d : ℕ) (r : Route)
  | join (cut : ℕ) (a b : Batch)

def Batch.ok : Batch → ℕ → ℕ → Bool
  | .row d r, lo, hi => decide (lo ≤ d) && decide (d < hi) && r.ok d
  | .join c a b, lo, hi =>
    decide (lo ≤ c) && decide (c ≤ hi) && a.ok lo c && b.ok c hi

def Batch.dims : Batch → List ℕ
  | .row d _ => [d]
  | .join _ a b => a.dims ++ b.dims

def Batch.count : Batch → ℕ
  | .row .. => 1
  | .join _ a b => a.count + b.count

theorem Batch.sound (b : Batch) (lo hi : ℕ) (h : b.ok lo hi) :
    b.dims.length = b.count ∧ b.dims.Nodup ∧
    ∀ d ∈ b.dims, lo ≤ d ∧ d < hi ∧ ExistsETF d := by
  induction b generalizing lo hi <;>
    simp only [Batch.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  case row d r =>
    simp only [dims, List.length_singleton, count, List.nodup_singleton,
      List.mem_singleton, forall_eq, true_and]
    exact ⟨h.1.1,h.1.2,r.sound d h.2⟩
  case join c a b ia ib =>
    obtain ⟨⟨⟨hl,hu⟩,ha⟩,hb⟩ := h
    obtain ⟨la,na,sa⟩ := ia lo c ha
    obtain ⟨lb,nb,sb⟩ := ib c hi hb
    simp only [dims, count, List.length_append, la, lb, true_and]
    refine ⟨na.append nb ?_, ?_⟩
    · intro d da db
      exact (sa d da).2.1.not_ge (sb d db).1
    · intro d hd
      rcases List.mem_append.mp hd with da | db
      · obtain ⟨l,u,e⟩ := sa d da
        exact ⟨l,lt_of_lt_of_le u hu,e⟩
      · obtain ⟨l,u,e⟩ := sb d db
        exact ⟨hl.trans l,u,e⟩

end FR09.Census
