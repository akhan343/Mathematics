module
public import SP03.SymAffineNextFullLink

/-! The last two invariant variables can occur internally in an ordered
word. Their products by the 54 shorter cubic representatives are also
part of the degree-four solve. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Full
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber SymHidden MvPolynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

def tiny (pivs targets : Keys) (s : ℕ) :=
  let i : Fin 11 := ⟨9+(s/54)%2,by omega⟩
  let j := 379+s%54
  let t := targets s
  decide (t < n ∨ (p ≤ t ∧ t < N)) &&
    order (Marked.anchor i :: Third.kept j) == decode 4 (pivs t)

def smallIndex (targets : Keys) (i : Fin 11) (j : Fin 433) :=
  targets ((i.val-9)*54+(j.val-379))

def entry (out : Keys) (t : ℕ) (r : Fin 1854) : k :=
  if t < n then digit (out r.val) t else if t = p+r.val then 1 else 0

theorem small_formula {pivs targets out : Keys}
    (names : between 0 h (named pivs))
    (eq : ∀ j : Fin n, value pivs j.val =
      ∑ r : Fin 1854, (digit (out r.val) j.val : k) • image (four r))
    (test : between 0 108 (tiny pivs targets))
    (i : Fin 11) (j : Fin 433) (lo : 9 ≤ i.val ∧ 379 ≤ j.val) :
    image (X (Marked.anchor i) * three j) =
      ∑ r : Fin 1854, entry out (smallIndex targets i j) r • image (four r) := by
  let s := (i.val-9)*54+(j.val-379)
  let t := targets s
  have f := test s (Nat.zero_le _) (by unfold s;omega)
  have u : (⟨9+(s/54)%2,by omega⟩ : Fin 11)=i := Fin.ext (by unfold s; simp; omega)
  simp only [tiny,u,show 379+s%54=j.val by unfold s;omega,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at f
  change image (word (Marked.anchor i :: Third.kept j.val)) =
    ∑ r : Fin 1854, entry out t r • image (four r)
  rw [ordered,f.2]
  rcases f.1 with a|⟨a,b⟩
  · simpa only [entry,ite_eq_left (show t<n from a),value] using eq ⟨t,a⟩
  change p ≤ t at a
  change t < N at b
  have notn : ¬t<n := by unfold p at a; unfold n;omega
  let k : Fin 1854 := ⟨t-p,by unfold N h at b;omega⟩
  have side (r : Fin 1854) : t=p+r.val ↔ r=k := by
    rw [← Fin.val_inj]
    dsimp only [k]
    omega
  simp only [entry,ite_eq_right notn,side,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  have r := beq_iff_eq.mp (names k.val (Nat.zero_le _) k.isLt)
  rw [← (side k).mpr rfl] at r
  change image (word (decode 4 (pivs t))) = _
  rw [← r]
  rfl

#print axioms small_formula
end SP03.SymAffine.Next.Full
end
