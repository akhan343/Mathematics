module
public import SP03.SymAffineNextBeta

/-! Two triangular blocks replace the first 803 quintics. The bottom
82 rows have an identity prefix on their pivot columns. The upper 721
rows can involve those 82 columns and use only the last 82 substitutions.
The trailing 1854 entries are allowed to be arbitrary quartics. -/
@[expose] public section
namespace SP03.SymAffine.Next.Beta
open High.Dense SymRank
open SymHidden (row between)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def boundary (r : ℕ) := if r < 721 then 721 else 803

def solveRow (w : ℕ) (C : Array ℕ) (r n : ℕ) :=
  (part 0 n w == unit r) &&
   mix 1569 1 (mix 1569 1 (part 803 1569 w) (row C r))
     (product 1569 (part n (803-n) w) ((C.toList.drop n).take (803-n))) == 0

def reduced (J C : Array ℕ) (r : ℕ) := solveRow (row J r) C r (boundary r)

noncomputable section
variable {J C : Array ℕ} {A5 : ℕ → Alg}

theorem equation {w r n : ℕ} (g : Good 4226 w) (hC : Table 803 1569 C.toList)
    (test : solveRow w C r n = true) (hr : r<n) (hn : n≤803) :
    eval 1569 (part 803 1569 w) P + eval 1569 (row C r) P +
      eval (803-n) (part n (803-n) w) (fun j => eval 1569 (row C (n+j)) P) = 0 := by
  have a := (part_ok g (by decide : 803+1569≤4226)).1
  have b := row_good hC r (by omega)
  have c := (part_ok g (by omega : n+(803-n)≤4226)).1
  have e := slice_table hC (by omega : n+(803-n)≤803)
  have m := (mix_ok a b (by decide : 1≤16000)).1
  have u := (High.Dense.product_ok e.1 c (by omega : 803-n ≤ 16000)).1
  rw [solveRow,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at test
  have y := congrArg (fun x => eval 1569 x P) test.2
  rw [eval_mix m u (by decide),eval_mix a b (by decide),Nat.cast_one,one_smul,one_smul,
    eval_product e.1 c (by omega),eval_zero] at y
  refine Eq.trans ?_ y
  apply congrArg (fun t => eval 1569 (part 803 1569 w) P + eval 1569 (row C r) P + t)
  refine eval_congr (fun _ _ => rfl) ?_
  intro j hj
  rw [e.2 j hj,index_toList]

theorem prior_split {w r n : ℕ} (g : Good 4226 w)
    (test : solveRow w C r n = true) (hr : r<n) (hn : n≤803) (y : ℕ → Alg) :
    eval 803 w y = y r + eval (803-n) (part n (803-n) w) (fun j => y (n+j)) := by
  have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1
  have u := range_eval g (by omega : n+(803-n)≤4226) y
  rwa [Nat.add_sub_of_le hn,← prefix_eval g (by omega : n≤4226),e,eval_unit _ hr] at u

theorem at_row {r n w : ℕ} (g : Good 4226 w) (hC : Table 803 1569 C.toList)
    (h : eval 4226 w A5 = 0)
    (test : solveRow w C r n = true) (hr : r<n) (hn : n≤803)
    (prior : ∀ u, n ≤ u → u < 803 → A5 u - eval 1569 (row C u) P ∈ sector 4)
    (id : ∀ u < 1569, A5 (803+u) = P u)
    (tail : ∀ u < 1854, A5 (2372+u) ∈ sector 4) :
    A5 r - eval 1569 (row C r) P ∈ sector 4 := by
  have e := equation g hC test hr hn
  have a := eval_sub (w:=part n (803-n) w)
    (v:=fun j => A5 (n+j)) (y:=fun j => eval 1569 (row C (n+j)) P)
    (n:=803-n) (fun j hj => prior _ (by omega) (by omega))
  have b := eval_mem (w:=w >>> (34*2372)) (v:=fun j => A5 (2372+j)) tail
  have v : eval 1569 (w >>> (34*803)) (fun j => A5 (803+j)) =
      eval 1569 (part 803 1569 w) P := by
    rw [part_eval g (by decide : 803+1569 ≤ 4226)]
    exact eval_congr (fun _ _ => rfl) id
  rw [split_eval 2372 1854,split_eval 803 1569,prior_split g test hr hn,v] at h
  have term (x y z t s u : Alg) (a : x+y+z+t=0) (b : z+s+u=0) :
      x-s = -((y-u)+t) := by
    calc
      _ = (x+y+z+t) - (z+s+u) - ((y-u)+t) := by abel
      _ = _ := by rw [a,b,sub_zero,zero_sub]
  rw [term _ _ _ _ _ _ h e]
  exact (sector 4).neg_mem ((sector 4).add_mem a b)

theorem reduction (hJ : Table 803 4226 J.toList) (hC : Table 803 1569 C.toList)
    (h : ∀ r < 803, eval 4226 (row J r) A5 = 0)
    (test : between 0 803 (reduced J C))
    (id : ∀ u < 1569, A5 (803+u) = P u)
    (tail : ∀ u < 1854, A5 (2372+u) ∈ sector 4) :
    ∀ u < 803, A5 u - eval 1569 (row C u) P ∈ sector 4 := by
  have last (u : ℕ) (lo : 721 ≤ u) (hi : u < 803) :
      A5 u - eval 1569 (row C u) P ∈ sector 4 := by
    have t := test u (Nat.zero_le _) hi
    rw [reduced,boundary,ite_eq_right (not_lt.mpr lo)] at t
    exact at_row (row_good hJ u hi) hC (h u hi) t hi le_rfl (by intros;omega) id tail
  intro u hi
  by_cases lo : u < 721
  · have t := test u (Nat.zero_le _) hi
    rw [reduced,boundary,ite_eq_left lo] at t
    exact at_row (row_good hJ u hi) hC (h u hi) t lo (by decide) last id tail
  exact last u (by omega) hi

#print axioms reduction
end
end SP03.SymAffine.Next.Beta
