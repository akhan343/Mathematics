import KE01.PackedOuter

/-! # Fair coins for every adaptive packed trial

A trial reads a flat block of independent, unbiased bits. The block
contains a Walsh sign vector, one fixed-length word per padded slot,
and the sign vectors for the posterior power tests. Zero-length words
implement deterministic selection. We prove exact equality of the
pushforward, then transport both the worst-case work bound and the
output law through the adaptive stopping rule.
-/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.PackedOuter
open Power Stack Recursive
variable {n j k q0 : ℕ} {U ω κ ε : ℝ} {A : Mat n}

private def separate (a b : ℕ) : Bits (a+b) ≃ Bits a × Bits b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private def blocks (a b : ℕ) : Bits (a*b) ≃ (Fin a → Bits b) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def selectorDepth (p : Early.Params n) :=
  depth p.L (FastEmbed.target p.k p.L / FastEmbed.order n)

def bitLength (p : Early.Params n) :=
  FastEmbed.order n + FastEmbed.order n * (2*selectorDepth p) + (1000*p.L)*n

theorem bitLength_setup (p : Early.Params n) :
    bitLength p = (2*(FastEmbed.setup n p.k p.L).val+1)*FastEmbed.order n + (1000*p.L)*n := by
  rw [FastEmbed.setup_eq,bitLength,selectorDepth]
  ring

theorem bitLength_bound (p : Early.Params n) :
    (FastEmbed.setup n p.k p.L).ops + bitLength p + 10000*p.L*(nnz p.A) ≤ overhead p := by
  rw [overhead,bitLength_setup,← add_assoc]
  have h := (FastEmbed.setup_spec n p.k p.L).2.1
  gcongr

def splitTape (p : Early.Params n) :
    Bits (bitLength p) ≃ (PowerApply.Tape n p.k p.L × (Fin (1000*p.L) → Bits n)) :=
  (separate _ _).trans (Equiv.prodCongr
    ((separate _ _).trans (Equiv.prodCongr (Equiv.refl _) (blocks _ _))) (blocks _ _))

def decode (p : Early.Params n) (x : Bits (bitLength p)) : Draw p :=
  (PowerApply.draw (splitTape p x).1, (splitTape p x).2)

theorem bit_weight (p : Early.Params n) (x : Bits (bitLength p)) :
    (fair (bitLength p)).mass x =
    PowerApply.tapeMass (splitTape p x).1 * (draws (1000*p.L) n).mass (splitTape p x).2 := by
  simp only [fair,draws,PowerApply.tapeMass,wordMass,PowerApply.wordLengths,
    prod_const,card_univ,Fintype.card_fin,bitLength,selectorDepth,inv_pow,←pow_mul,
    pow_add,_root_.mul_inv_rev]
  ring

theorem decode_avg (p : Early.Params n) (F : Draw p → ℝ) :
    (fair (bitLength p)).avg (fun x => F (decode p x)) = (law p).avg F := by
  let g := fun w : PowerApply.Tape n p.k p.L × (Fin (1000*p.L) → Bits n) =>
    PowerApply.tapeMass w.1 * (draws (1000*p.L) n).mass w.2 * F (PowerApply.draw w.1,w.2)
  calc
    _ = ∑ w, g w := by
      simp only [History.avg,bit_weight,decode]
      exact (splitTape p).sum_comp g
    _ = _ := by
      rw [Fintype.sum_prod_type,law,branch_avg,← PowerApply.draw_avg]
      simp only [g,History.avg,mul_sum,mul_assoc]

theorem decode_law (p : Early.Params n) (z : Draw p) :
    (∑ x : Bits (bitLength p) with decode p x = z, (fair (bitLength p)).mass x) =
    (law p).mass z := by
  simpa [History.avg,sum_filter] using decode_avg p (fun y => if y = z then 1 else 0)

theorem check_bits (pack : Pack) (p : Early.Params n) (z : Draw p) :
    bitLength p ≤ (check pack p z).ops := by
  have h := bitLength_bound p
  simp only [check]
  omega

/-- No probability oracle is part of this syntax. A node reads fresh
independent signs. A zero-bit node can charge deterministic work. -/
inductive CoinTree (n : ℕ) : Type
  | stop (result : Option (Vec n))
  | flip (size : ℕ) (cost : Bits size → ℕ) (paid : ∀ x, size ≤ cost x)
      (next : Bits size → CoinTree n)

namespace CoinTree

def run : CoinTree n → Metered n
  | stop y => .stop y
  | flip l c _ f => .draw (fair l) fair_total c (fun x => run (f x))

/-- The number of fair bits used along each branch in isolation. -/
def BitsWithin : CoinTree n → ℝ → Prop
  | stop _, t => 0 ≤ t
  | flip l _ _ f, t => ∀ x, BitsWithin (f x) (t - l)

theorem bitsWithin {c : CoinTree n} {t : ℝ} (h : c.run.Within t) : c.BitsWithin t := by
  induction c generalizing t with
  | stop => exact h
  | flip l cost paid f ih =>
    exact fun x => ih x ((Metered.Within.mono (r := (f x).run) (h x))
      (sub_le_sub_left (Nat.cast_le.mpr (paid x)) t))

/-- Equality of output distributions by all test functions. Work
and safety hold pathwise even if the original tree contains unreachable
states. -/
structure Implements (c : CoinTree n) (r : Metered n) : Prop where
  mean : ∀ F, c.run.erase.mean F = r.erase.mean F
  safe : ∀ {P}, r.erase.Safe P → c.run.erase.Safe P
  within : ∀ {t}, r.Within t → c.run.Within t

theorem implements_stop (y : Option (Vec n)) : Implements (.stop y) (.stop y) :=
  ⟨fun _ => rfl, fun h => h, fun h => h⟩

theorem implements_flip {Ω : Type} [Fintype Ω] {p : History Ω} {hp : totalMass p = 1}
    {l : ℕ} {d : Bits l → Ω} {c : Ω → ℕ} {hc : ∀ x, l ≤ c (d x)}
    {f : Bits l → CoinTree n} {g : Ω → Metered n}
    (hd : ∀ F, (fair l).avg (fun x => F (d x)) = p.avg F)
    (h : ∀ x, Implements (f x) (g (d x))) :
    Implements (.flip l (fun x => c (d x)) hc f) (.draw p hp c g) := by
  constructor
  · intro F
    simp only [run,Metered.erase,Run.mean]
    rw [← hd]
    exact congrArg _ (funext fun x => (h x).mean F)
  · intro P hs x
    exact (h x).safe (hs (d x))
  · intro t ht x
    exact (h x).within (ht (d x))

def charge (m : ℕ) (c : CoinTree n) : CoinTree n :=
  .flip 0 (fun _ => m) (fun _ => Nat.zero_le m) (fun _ => c)

theorem Implements.charge {c : CoinTree n} {r : Metered n}
    (h : c.Implements r) (m : ℕ) : (c.charge m).Implements (pay m r) := by
  constructor
  · intro F
    simp [CoinTree.charge,run,pay,Metered.erase,Run.mean,Trial.seed,History.avg,fair,
      h.mean]
  · intro P hs _
    exact h.safe (hs ())
  · intro t ht _
    exact h.within (ht ())

end CoinTree

def coinLoop (pack : Pack) (d : Input n) (hs : d.κ ≤ d.k) (j : ℕ) (hj : Reached d.A j) :
    CoinTree n :=
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  .flip (bitLength p) (fun x => (check pack p (decode p x)).ops)
    (fun x => check_bits pack p (decode p x)) fun x =>
      if h : advance pack p (decode p x) then
        coinLoop pack d hs (j+1) (proceed p (decode p x) h)
      else .stop (accept pack p (decode p x))
termination_by d.limit - j
decreasing_by have hi : j+1 ≤ d.limit := d.bounded (proceed p (decode p x) h); omega

theorem coinLoop_implements (pack : Pack) (d : Input n) (hs : d.κ ≤ d.k)
    (j : ℕ) (hj : Reached d.A j) :
    (coinLoop pack d hs j hj).Implements (loop pack d hs j hj) := by
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  rw [coinLoop,loop]
  refine CoinTree.implements_flip (c := fun z => (check pack p z).ops) (decode_avg p) ?_
  intro x
  split
  next h => exact coinLoop_implements pack d hs (j+1) (proceed p (decode p x) h)
  next => exact CoinTree.implements_stop _
termination_by d.limit - j
decreasing_by
  have hi : j+1 ≤ d.limit := d.bounded (proceed (pack:=pack) p (decode p x) (by assumption))
  omega

def coinHybrid (pack : Pack) (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    CoinTree n :=
  if h : (k:ℝ) ≤ κ then
    let y := Baseline.solve A b ε
    .charge y.ops (.stop (some y.val))
  else
    let hk : 1 ≤ k := by exact_mod_cast hκ.trans (not_le.mp h).le
    let d := prepare b hk hkn hA hκ htail he he'
    .charge (64*nnz A) (coinLoop pack d (not_le.mp h).le 0 (reached_zero d.A))

theorem coinHybrid_implements (pack : Pack) (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    (coinHybrid pack b hkn hA hκ htail he he').Implements
      (hybrid pack b hkn hA hκ htail he he') := by
  rw [coinHybrid,hybrid]
  split
  · exact (CoinTree.implements_stop _).charge _
  · exact (coinLoop_implements _ _ _ 0 _).charge _

def coordinateCoins (pack : Pack) (c : Coordinates n n) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    CoinTree n :=
  coinHybrid pack b hkn hA hκ ((div_le_iff₀ (sv_pos (by omega) hA)).mp ht) he he'

theorem coordinate_implements (pack : Pack) (c : Coordinates n n) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    (coordinateCoins pack c b hkn hA hκ ht he he').Implements
      (coordinateSolver pack c b hkn hA hκ ht he he') :=
  coinHybrid_implements pack b hkn hA hκ _ he he'

/-- Instantiating the packed contract yields an adaptive fair-coin
implementation with the same work bound. Each flip is charged inside
the work ledger. The last conjunct bounds the bit count separately. -/
theorem coordinate_fair {pack : Pack} (spec : Spec pack U q0 ω) (c : Coordinates n n)
    (hc : ∀ i j h, c.value i j h ≠ 0) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    let r := coordinateCoins pack c b hkn hA hκ ht he he'
    let P := fun x => norm₂ (c.mat *ᵥ x - b) ≤ ε * norm₂ b
    let t := constant U q0 *
        (1 + Real.log ((n:ℝ) * (sv c.mat 0 / sv c.mat (n-1)) / ε))^(q0+4) *
          ((c.entries:ℝ)*κ + (k:ℝ)^ω)
    r.run.erase.Safe P ∧ 99/100 ≤ r.run.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.run.Within t ∧ r.BitsWithin t := by
  intro r P t
  have h := coordinate_implements pack c b hkn hA hκ ht he he'
  obtain ⟨hs,hp,hw⟩ := coordinate_packed spec c hc b hkn hA hκ ht he he'
  exact ⟨h.safe hs, hp.trans_eq (h.mean _).symm, h.within hw, CoinTree.bitsWithin (h.within hw)⟩

#print axioms decode_law
#print axioms bitLength_bound
#print axioms coordinate_implements
#print axioms coordinate_fair
end KE01.TracePower.PackedOuter
