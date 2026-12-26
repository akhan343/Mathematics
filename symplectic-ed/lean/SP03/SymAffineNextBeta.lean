module
public import SP03.SymAffineHighBlock
public import SP03.SymAffineNextPencilDigits

/-! Contract the first 803 coordinates of an unreduced quintic action
against the reduction matrix, add its next 1569 coordinates and drop
the trailing quartics modulo the fourth filtered piece. The check connects
34-bit rows to the 10-bit input of the degree-six calculation. -/
@[expose] public section
namespace SP03.SymAffine.Next.Beta
open High.Dense SymRank
open SymHidden (row between)
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

def shrink (C : Array ℕ) (w : ℕ) :=
  mix 1569 1 (product 1569 (part 0 803 w) C.toList) (part 803 1569 w)

def check (B C a : Array ℕ) (j : ℕ) :=
  shrink C (row B j) == P6.widen 10 1569 (row a j)

noncomputable section

def P (u : ℕ) := image (low ⟨u%3423,by omega⟩)

theorem shrink_eval {C : Array ℕ} {w : ℕ} (g : Good 4226 w) (t : Table 803 1569 C.toList) :
    eval 1569 (shrink C w) P =
      eval 803 w (fun j => eval 1569 (row C j) P) +
      eval 1569 (w >>> (34*803)) P := by
  have a := (part_ok g (by decide : 0+803 ≤ 4226)).1
  have b := (part_ok g (by decide : 803+1569 ≤ 4226)).1
  have c := (High.Dense.product_ok t a (by decide)).1
  rw [shrink,eval_mix c b (by decide : 1≤16000),Nat.cast_one,one_smul,
    eval_product t a (by decide),prefix_eval g (by decide : 803 ≤ 4226),
    part_eval g (by decide : 803+1569 ≤ 4226)]
  simp only [index_toList]

theorem eval_mem {n w : ℕ} {v : ℕ → Alg} (e : ∀ j<n, v j ∈ sector 4) :
    eval n w v ∈ sector 4 :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (e _ j.isLt)

theorem eval_sub {n w : ℕ} {v y : ℕ → Alg} (e : ∀ j<n, v j - y j ∈ sector 4) :
    eval n w v - eval n w y ∈ sector 4 := by
  have h := eval_mem (w:=w) (v:=fun j => v j - y j) e
  simpa only [eval,smul_sub,Finset.sum_sub_distrib] using h

variable {B C a : Array ℕ} {A5 : ℕ → Alg} {i : Fin 11}
    (goodB : ∀ j < 1421, Good 4226 (row B j))
    (goodC : Table 803 1569 C.toList)
    (test : between 0 1421 (check B C a))
    (e : ∀ j : Fin 1421, g i * image (four (Fin.castAdd 433 j)) = eval 4226 (row B j.val) A5)
    (d : ∀ u < 803, A5 u - eval 1569 (row C u) P ∈ sector 4)
    (id : ∀ u < 1569, A5 (803+u) = P u)
    (tail : ∀ u < 1854, A5 (2372+u) ∈ sector 4)

include goodC d id tail in
theorem canonical {w : ℕ} (b : Good 4226 w) :
    eval 4226 w A5 - eval 1569 (shrink C w) P ∈ sector 4 := by
  rw [shrink_eval b goodC,split_eval 2372 1854,split_eval 803 1569]
  have u : eval 1569 (w >>> (34*803)) (fun j => A5 (803+j)) =
      eval 1569 (w >>> (34*803)) P := eval_congr (fun _ _ => rfl) id
  rw [u]
  have l := eval_sub (w:=w) (v:=A5) (y:=fun j => eval 1569 (row C j) P) d
  have r := eval_mem (w:=w >>> (34*2372)) (v:=fun j => A5 (2372+j)) tail
  convert (sector 4).add_mem l r using 1
  abel

theorem read_ten (a : Array ℕ) (j : Fin 1421) :
    eval 1569 (P6.widen 10 1569 (row a j.val)) P =
      ∑ t : Fin 1569, (mat10 (n:=1421) a j t) • image (low ⟨t.val,by omega⟩) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : (⟨t.val % 3423,by omega⟩ : Fin 3423) = ⟨t.val,by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [P6.widen10 _ t.isLt,P,e]
  rfl

include goodB goodC test e d id tail in
theorem valid : High.Beta.Valid a i := by
  intro j
  have c := canonical goodC d id tail (goodB j.val j.isLt)
  rw [beq_iff_eq.mp (test j.val (Nat.zero_le _) j.isLt),← e j,read_ten a j] at c
  exact c

#print axioms valid
end
end SP03.SymAffine.Next.Beta
