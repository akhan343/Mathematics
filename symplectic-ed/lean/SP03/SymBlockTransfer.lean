module
public import SP03.SymBoundaryCubic
public import SP03.SymBlockCheck
public import SP03.SymHiddenTransfer

/-! A block need only agree with the indicated commutations coefficient by
coefficient. Cross-character zeros are included in this condition. No rank
or permutation assumptions enter the transfer. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail.Cubic
open scoped Classical

def code (s : Slot 400) := 32*s.2.val + s.1.val

theorem injective : Function.Injective code := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have ha : a.val < 32 := a.isLt
  have hc : c.val < 32 := c.isLt
  change 32*b.val + a.val = 32*d.val + c.val at e
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

variable (L : Lists) (p : Bool)

def commutation (t : ℕ) : Missing L → F :=
  let i : Letter := ⟨t%32,Nat.mod_lt _ (by decide)⟩
  let j : Letter := ⟨t/32%32,Nat.mod_lt _ (by decide)⟩
  let l : Letter := ⟨t/1024%32,Nat.mod_lt _ (by decide)⟩
  expansion L p i j l - expansion L p j i l

theorem commutation_valid (t : ℕ) :
    (∑ k, commutation L p t k • values L k) ∈ Target L p := by
  let i : Letter := ⟨t%32,Nat.mod_lt _ (by decide)⟩
  let j : Letter := ⟨t/32%32,Nat.mod_lt _ (by decide)⟩
  let l : Letter := ⟨t/1024%32,Nat.mod_lt _ (by decide)⟩
  have h := (Target L p).sub_mem (expand L p j i l (coeffs L p j)) (expand L p i j l (coeffs L p i))
  rw [mul_left_comm (X j : R) (X i),sub_sub_sub_cancel_left] at h
  simpa only [commutation,i,j,l,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib] using h

def delta (t : ℕ) (k : Missing L) : F := if t = code k.val then 1 else 0

def variableAt (t : ℕ) : R := ∑ k, delta L t k • values L k

theorem variable_eq (k : Missing L) : variableAt L (code k.val) = values L k := by
  have eq (r : Missing L) : code k.val = code r.val ↔ k = r :=
    ⟨fun e => Subtype.ext (injective e),fun e => by rw [e]⟩
  simp [variableAt,delta,eq,ite_smul]

def Agrees (b : Block) : Prop :=
  ∀ (i : Fin b.n) (k : Missing L), commutation L p (row b.sources i.val) k =
    ∑ j : Fin b.n, mat b.n b.coeff i j * delta L (row b.columns j.val) k

theorem resolved {b : Block} (test : b.valid = true) (eq : Agrees L p b) (j : Fin b.n) :
    variableAt L (row b.columns j.val) ∈ Target L p := by
  apply SymHidden.solve (u:=fun j : Fin b.n => variableAt L (row b.columns j.val))
    (SymHidden.det_ok (a:=b.coeff) (b:=b.inverse) test) _ j
  intro i
  have h := commutation_valid L p (row b.sources i.val)
  simp only [eq i,Finset.sum_smul] at h
  rw [Finset.sum_comm] at h
  simpa only [variableAt,Finset.smul_sum,smul_smul] using h

theorem by_blocks {blocks : ℕ → Block} {slots routes : Array ℕ}
    (all_ok : ∀ i : Fin 8, (blocks i.val).valid = true)
    (cover : ∀ k : Missing L, ∃ t : Fin 643, row slots t.val = code k.val)
    (routing : Routed blocks slots routes = true)
    (eq : ∀ i : Fin 8, Agrees L p (blocks i.val)) :
    Edge p 2 letters links L.a3 := by
  intro i j h n
  let k : Missing L := ⟨(i,j),h,n⟩
  obtain ⟨t,r⟩ := cover k
  obtain ⟨l,s,a⟩ := routed routing t
  have v := resolved L p (all_ok l) (eq l) s
  rw [a,r,variable_eq] at v
  exact v

#print axioms by_blocks
end Tail.Cubic
end SP03.SymBoundary
end
