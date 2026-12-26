module
public import SP03.SymAffineHighBlend

/-! The free positions of the ordinary degree-five quotient. Of the
5670 slots, 4226 are retained. Each of the others has an explicit
linear combination of the 1444 certified commutation identities. -/
@[expose] public section
namespace SP03.SymAffine.High.Quintic
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row F between)
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

def pivot (i : ℕ) :=
  if i<1293 then i else if i<1298 then i+15 else if i<1299 then i+17 else i+54

def free (i : ℕ) :=
  if i<15 then i+1293 else if i<17 then i+1298 else if i<54 then i+1299 else i+1444

def pad (w : ℕ) :=
  glue 1293 0 (widen 15 4357 5 (widen 17 4354 1 (widen 54 4172 145 w)))

def testSolve (R L T : Array ℕ) (i : ℕ) :=
  mix 5670 1 (blend 5670 (row L i) R) (pad (row T i)) == unit (pivot i)

variable {w : ℕ} {R L T : Array ℕ}
variable {A : Type} [CommRing A] [Algebra F A]

theorem good_pad (h : Good 4226 w) : Good 5670 (pad w) := by
  have a := widen_ok (m:=54) (n:=4172) h 145
  have b := widen_ok (m:=17) (n:=4354) a 1
  have c := widen_ok (m:=15) (n:=4357) b 5
  exact (glue_ok (good_zero 1293) c).1

theorem eval_pad (h : Good 4226 w) (y : ℕ → A) :
    eval 5670 (pad w) y = eval 4226 w (y ∘ free) := by
  have a := widen_ok (m:=54) (n:=4172) h 145
  have b := widen_ok (m:=17) (n:=4354) a 1
  have c := widen_ok (m:=15) (n:=4357) b 5
  have z := eval_glue (good_zero 1293) c y
  rw [eval_zero,zero_add] at z
  refine z.trans ?_
  refine (eval_widen (m:=15) (n:=4357) b 5 _).trans ?_
  refine (eval_widen (m:=17) (n:=4354) a 1 _).trans ?_
  refine (eval_widen (m:=54) (n:=4172) h 145 _).trans ?_
  refine eval_congr (fun _ _ => rfl) fun i _ => ?_
  rw [Function.comp_apply,free]
  apply congrArg y
  split_ifs <;> omega

theorem solve {y : ℕ → A} (hr : rightOK 1444 5670 R = true) (ht : Table 1444 4226 T.toList)
    (zero : ∀ i<1444, eval 5670 (row R i) y = 0)
    (tests : between 0 1444 (testSolve R L T)) (i : ℕ) (hi : i<1444) :
    y (pivot i) = eval 4226 (row T i) (y ∘ free) := by
  have t := row_good ht _ hi
  have g := (blend_ok hr (by decide) (row L i)).1
  have p : pivot i < 5670 := by unfold pivot;split_ifs <;> omega
  have eq := congrArg (fun w => eval 5670 w y)
    (beq_iff_eq.mp (tests i (Nat.zero_le _) hi))
  change eval 5670 (mix 5670 1 (blend 5670 (row L i) R) (pad (row T i))) y =
    eval 5670 (unit (pivot i)) y at eq
  rw [eval_mix g (good_pad t) (by decide),blend_zero hr (by decide) zero,
    zero_add,Nat.cast_one,one_smul,eval_pad t,eval_unit _ p] at eq
  exact eq.symm

#print axioms solve
end SP03.SymAffine.High.Quintic
end
