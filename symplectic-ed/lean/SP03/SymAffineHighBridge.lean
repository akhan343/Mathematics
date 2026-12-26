module
public import SP03.SymAffineHighApply
public import SP03.SymAffineHighResidual
public import SP03.SymAffineHighWeights
public import SP03.SymAffineHighFourData
public import SP03.SymAffineHighSolveBlock14
public import SP03.SymAffineNextBetaConcrete

/-! Assemble the independent checks. The determinant used to generate
the witness rows is irrelevant to this proof. Every reduction follows
from an explicit linear combination checked in the residue field. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymHidden (row between)
open _root_.SP03.SymAffine.High.Dense (table eval)
open Quartic (B)
open Quintic.Data (R T D)
open Sextic.Data (W Q)
open Next.Beta (J C)
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace Quartic
open Next.Full (solved relation words_ok)
open Next.Full.Data (pivs out)

theorem pivots : Quartic.solved pivs out :=
  Next.Full.solved Next.Full.Data.pairs_ok Next.Full.Data.route_ok Next.Full.Data.back_ok
    (relation Next.Full.Data.pairs_ok Next.Full.Data.col_ok Next.Full.Data.tail_ok
      Next.Full.Data.unit_ok)
    Next.Full.Data.small_ok Next.Full.Data.product_ok words_ok

theorem correct : Quintic.Correct B := by
  have t (i : ℕ) (hi : i<11) := table (good i (Nat.zero_le _) hi)
  refine ⟨t,gather (codes:=row codes) pivots words_ok Next.suffix_ok t ?_⟩
  intro i hi j hj
  have e := rows (i*433+j) (Nat.zero_le _) (by omega)
  simpa only [rowTest,show (i*433+j)/433=i by omega,show (i*433+j)%433=j by omega] using e

#print axioms correct
end Quartic

namespace Quintic.Data

theorem reductions (h : between 0 1444 (test B)) : Quintic.Reduced T := by
  apply Quintic.solve dims (table targets) _ solved1444
  intro i hi
  have p := decide_eq_true_eq.mp (indices i (Nat.zero_le _) hi)
  rw [beq_iff_eq.mp (h i (Nat.zero_le _) hi)]
  exact Quartic.correct.relation_zero p.1 p.2.1 p.2.2.1 p.2.2.2

end Quintic.Data

structure Certificates : Prop where
  folded : between 0 1444 (Quintic.Data.test B)
  powers : ∀ i, 0 < i → i<7 → between 0 1854 (Quintic.mulTest B D T (Quintic.Data.code i) i)
  cancel : between 0 803 (Sextic.test D J W Q)

namespace Certificates
variable (c : Certificates)

theorem actions (c : Certificates) : Quintic.Acting D :=
  Quintic.mul_ok Quartic.correct (Quintic.Data.reductions c.folded) Quintic.Data.tables
    (fun i lo hi t ht => c.powers i lo hi t (Nat.zero_le _) ht)

theorem relations (c : Certificates) : Sextic.Vanish J 803 :=
  Sextic.Correct.vanish ⟨Quintic.Data.tables,c.actions⟩
    ⟨table Next.Beta.okJ,table Sextic.Data.comm,table Sextic.Data.extra⟩ c.cancel

theorem projected (c : Certificates) : Relations C :=
  Next.Beta.concrete c.relations same_low same_tail

theorem fifth (c : Certificates) : U₅ ≤ lowSpace :=
  apply_fifth c.actions c.projected

theorem act (c : Certificates) (i : Fin 11) (hi : i.val < 6) (j : Fin 1421) :
    g i * image (four (Fin.castAdd 433 j)) = eval 4226 (row (D (i.val+1)) j.val) A5 := by
  rw [← x_fixed]
  exact c.actions (i.val+1) (by omega) (by omega) _ (by omega)

#print axioms fifth
end Certificates
end SP03.SymAffine.High
end
