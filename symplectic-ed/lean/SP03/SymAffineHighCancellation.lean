module
public import SP03.SymAffineHighBalance

/-! First combine 1767 sextic commutations. For the last 82 reductions,
also use products of earlier quintic relations by the six fixed variables.
The result of ordering the products has no degree-six terms. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High.Sextic
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row)
open Quartic (Actions)

def gap : Section := ⟨0,654,669,5,676,1⟩

def pairs (D : Actions) (w : ℕ) :=
  joinRows (pair D (.single 0 145) (part 0 145 w) 3 2)
  (joinRows (pair D (.single 0 145) (part 145 145 w) 4 2)
  (joinRows (pair D gap (part 290 660 w) 4 3)
  (joinRows (pair D (.single 0 145) (part 950 145 w) 5 2)
  (joinRows (pair D (.single 0 630) (part 1095 630 w) 5 3)
            (pair D (.single 0 42) (part 1725 42 w) 6 2)))))

def additional (J : Array ℕ) (v i : ℕ) :=
  if i=0 then 0
  else product 4226 (part (721*(i-1)) 721 v) (J.toList.take 721)

def weights (D : Actions) (J W Q : Array ℕ) (i : ℕ) :=
  let u := pairs D (row W i)
  if i < 721 then u else joinRows u (additional J (row Q (i-721)))

def test (D : Actions) (J W Q : Array ℕ) (i : ℕ) :=
  (plan D).fold 7 (weights D J W Q i) == glue 3377 0 (row J i)

end SP03.SymAffine.High.Sextic
end
