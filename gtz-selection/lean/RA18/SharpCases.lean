module
public import RA18.SharpGraph
@[expose] public section
/-! Finite sign analysis with a fixed positive triangle.
Regenerate with experiments/critical_generate.py. -/
noncomputable section
namespace RA18.Coherence.Sharp
open Tag
variable {u : U}

private def Possibilities (u : U) (j : Fin 5) : Prop :=
  (Mark M (gram u 0 j) ∧ Mark M (gram u 1 j) ∧ Mark p (gram u 2 j)) ∨
  (Mark M (gram u 0 j) ∧ Mark p (gram u 1 j) ∧ Mark M (gram u 2 j)) ∨
  (Mark m (gram u 0 j) ∧ Mark M (gram u 1 j) ∧ Mark M (gram u 2 j)) ∨
  (Mark m (gram u 0 j) ∧ Mark M (gram u 1 j) ∧ Mark P (gram u 2 j)) ∨
  (Mark m (gram u 0 j) ∧ Mark P (gram u 1 j) ∧ Mark M (gram u 2 j)) ∨
  (Mark m (gram u 0 j) ∧ Mark P (gram u 1 j) ∧ Mark P (gram u 2 j))

set_option maxHeartbeats 1000000 in
private lemma nextSlot (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (h03 : gram u 0 3 ≤ 0) : Possibilities u 3 := by
  unfold Possibilities
  rcases split_minus (h.bound 0 3 (by decide)) h03 with e03|e03 <;>
    rcases split_edge (h.bound 1 3 (by decide)) with e13|e13|e13|e13 <;>
    rcases split_edge (h.bound 2 3 (by decide)) with e23|e23|e23|e23
  · exact False.elim (single (h.shift (p := ![1,2,0,3,4]) (by decide) ![false,false,false,false,false]) e12 e01.sym e13 e02.sym e23 e03)
  · exact False.elim (mixed (h.fail 2 1 3 (by decide) (by decide) (by decide)) e12.sym e23 e13 rfl rfl rfl rfl)
  · exact False.elim (all_large (h.fail 0 2 3 (by decide) (by decide) (by decide)) e02 e03 e23 rfl rfl rfl rfl)
  · exact Or.inl ⟨e03,e13,e23⟩
  · exact False.elim (mixed (h.fail 1 2 3 (by decide) (by decide) (by decide)) e12 e13 e23 rfl rfl rfl rfl)
  · exact False.elim (all_small (h.fail 1 2 3 (by decide) (by decide) (by decide)) e12 e13 e23 rfl rfl rfl)
  · exact False.elim (all_large (h.fail 0 2 3 (by decide) (by decide) (by decide)) e02 e03 e23 rfl rfl rfl rfl)
  · exact False.elim (all_small (h.fail 1 2 3 (by decide) (by decide) (by decide)) e12 e13 e23 rfl rfl rfl)
  · exact False.elim (all_large (h.fail 0 1 3 (by decide) (by decide) (by decide)) e01 e03 e13 rfl rfl rfl rfl)
  · exact False.elim (all_large (h.fail 0 1 3 (by decide) (by decide) (by decide)) e01 e03 e13 rfl rfl rfl rfl)
  · exact False.elim (all_large (h.fail 0 1 3 (by decide) (by decide) (by decide)) e01 e03 e13 rfl rfl rfl rfl)
  · exact False.elim (all_large (h.fail 0 1 3 (by decide) (by decide) (by decide)) e01 e03 e13 rfl rfl rfl rfl)
  · exact Or.inr (Or.inl ⟨e03,e13,e23⟩)
  · exact False.elim (all_small (h.fail 1 2 3 (by decide) (by decide) (by decide)) e12 e13 e23 rfl rfl rfl)
  · exact False.elim (all_large (h.fail 0 2 3 (by decide) (by decide) (by decide)) e02 e03 e23 rfl rfl rfl rfl)
  · exact False.elim (all_small (h.fail 1 2 3 (by decide) (by decide) (by decide)) e12 e13 e23 rfl rfl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨e03,e13,e23⟩))
  · exact False.elim (mixed (h.fail 2 1 3 (by decide) (by decide) (by decide)) e12.sym e23 e13 rfl rfl rfl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e03,e13,e23⟩)))
  · exact False.elim (mixed (h.fail 3 0 2 (by decide) (by decide) (by decide)) e03.sym e23.sym e02 rfl rfl rfl rfl)
  · exact False.elim (mixed (h.fail 1 2 3 (by decide) (by decide) (by decide)) e12 e13 e23 rfl rfl rfl rfl)
  · exact False.elim (all_small (h.fail 1 2 3 (by decide) (by decide) (by decide)) e12 e13 e23 rfl rfl rfl)
  · exact False.elim (path (h.shift (p := ![0,3,1,2,4]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e01 e02 (e13.sym.flip true false) (e23.sym.flip true false) e12)
  · exact False.elim (mixed (h.fail 3 0 2 (by decide) (by decide) (by decide)) e03.sym e23.sym e02 rfl rfl rfl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e03,e13,e23⟩))))
  · exact False.elim (path (h.shift (p := ![0,3,2,1,4]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e02 e01 (e23.sym.flip true false) (e13.sym.flip true false) e12.sym)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e03,e13,e23⟩)))))
  · exact False.elim (mixed (h.fail 3 0 2 (by decide) (by decide) (by decide)) e03.sym e23.sym e02 rfl rfl rfl rfl)
  · exact False.elim (mixed (h.fail 3 0 1 (by decide) (by decide) (by decide)) e03.sym e13.sym e01 rfl rfl rfl rfl)
  · exact False.elim (mixed (h.fail 3 0 1 (by decide) (by decide) (by decide)) e03.sym e13.sym e01 rfl rfl rfl rfl)
  · exact False.elim (mixed (h.fail 3 0 1 (by decide) (by decide) (by decide)) e03.sym e13.sym e01 rfl rfl rfl rfl)
  · exact False.elim (mixed (h.fail 3 0 1 (by decide) (by decide) (by decide)) e03.sym e13.sym e01 rfl rfl rfl rfl)

set_option maxHeartbeats 1000000 in
private lemma slot0 (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (hx : Mark M (gram u 0 3) ∧ Mark M (gram u 1 3) ∧ Mark p (gram u 2 3)) (hy : Possibilities u 4) : False := by
  obtain ⟨e03,e13,e23⟩ := hx
  unfold Possibilities at hy
  rcases hy with ⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩ <;>
    rcases split_edge (h.bound 3 4 (by decide)) with e34|e34|e34|e34
  · exact clique (h.shift (p := ![0,1,3,4,2]) (by decide) ![false,false,false,false,false]) e01 e03 e04 e13 e14 e34
  · exact all_small (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl
  · exact all_large (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl
  · exact single (h.shift (p := ![1,4,0,3,2]) (by decide) ![false,false,false,false,false]) e14 e01.sym e13 e04.sym e34.sym e03
  · exact mixed (h.fail 4 1 3 (by decide) (by decide) (by decide)) e14.sym e34.sym e13 rfl rfl rfl rfl
  · exact all_large (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact cycle (h.shift (p := ![1,3,2,4,0]) (by decide) ![false,false,false,false,false]) e13 e12 e14 e01.sym e23.sym e34 e03.sym e24 e02.sym e04.sym
  · exact two (h.shift (p := ![1,3,2,0,4]) (by decide) ![false,false,false,false,false]) e13 e12 e01.sym e14 e23.sym e03.sym e34 e02.sym e24 e04
  · exact mixed (h.fail 3 2 4 (by decide) (by decide) (by decide)) e23.sym e34 e24 rfl rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl
  · exact oneLarge (h.shift (p := ![1,3,2,4,0]) (by decide) ![false,false,true,false,false]) e13 (e12.flip false true) e14 e01.sym (e23.sym.flip false true) e34 e03.sym (e24.flip true false) (e02.sym.flip true false) e04.sym
  · exact path (h.shift (p := ![0,4,3,2,1]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e03 e02 (e34.sym.flip true false) (e24.sym.flip true false) e23.sym
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 3 2 4 (by decide) (by decide) (by decide)) e23.sym e34 e24 rfl rfl rfl rfl
  · exact single (h.shift (p := ![0,4,1,3,2]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e01 e03 (e14.sym.flip true false) (e34.sym.flip true false) e13
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact path (h.shift (p := ![0,4,3,2,1]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e03 e02 (e34.sym.flip true false) (e24.sym.flip true false) e23.sym
  · exact single (h.shift (p := ![0,4,1,3,2]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e01 e03 (e14.sym.flip true false) (e34.sym.flip true false) e13
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl

set_option maxHeartbeats 1000000 in
private lemma slot1 (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (hx : Mark M (gram u 0 3) ∧ Mark p (gram u 1 3) ∧ Mark M (gram u 2 3)) (hy : Possibilities u 4) : False := by
  obtain ⟨e03,e13,e23⟩ := hx
  unfold Possibilities at hy
  rcases hy with ⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩ <;>
    rcases split_edge (h.bound 3 4 (by decide)) with e34|e34|e34|e34
  · exact single (h.shift (p := ![1,3,0,4,2]) (by decide) ![false,false,false,false,false]) e13 e01.sym e14 e03.sym e34 e04
  · exact mixed (h.fail 3 1 4 (by decide) (by decide) (by decide)) e13.sym e34 e14 rfl rfl rfl rfl
  · exact all_large (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact cycle (h.shift (p := ![1,4,2,3,0]) (by decide) ![false,false,false,false,false]) e14 e12 e13 e01.sym e24.sym e34.sym e04.sym e23 e02.sym e03.sym
  · exact clique (h.shift (p := ![0,2,3,4,1]) (by decide) ![false,false,false,false,false]) e02 e03 e04 e23 e24 e34
  · exact all_small (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl
  · exact all_large (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl
  · exact two (h.shift (p := ![2,3,1,0,4]) (by decide) ![false,false,false,false,false]) e23 e12.sym e02.sym e24 e13.sym e03.sym e34 e01.sym e14 e04
  · exact mixed (h.fail 3 1 4 (by decide) (by decide) (by decide)) e13.sym e34 e14 rfl rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 3 1 4 (by decide) (by decide) (by decide)) e13.sym e34 e14 rfl rfl rfl rfl
  · exact single (h.shift (p := ![0,4,2,3,1]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e02 e03 (e24.sym.flip true false) (e34.sym.flip true false) e23
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl
  · exact oneLarge (h.shift (p := ![2,3,1,4,0]) (by decide) ![false,false,true,false,false]) e23 (e12.sym.flip false true) e24 e02.sym (e13.sym.flip false true) e34 e03.sym (e14.flip true false) (e01.sym.flip true false) e04.sym
  · exact path (h.shift (p := ![0,4,3,1,2]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e03 e01 (e34.sym.flip true false) (e14.sym.flip true false) e13.sym
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact path (h.shift (p := ![0,4,3,1,2]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e03 e01 (e34.sym.flip true false) (e14.sym.flip true false) e13.sym
  · exact single (h.shift (p := ![0,4,2,3,1]) (by decide) ![false,true,false,false,false]) (e04.flip false true) e02 e03 (e24.sym.flip true false) (e34.sym.flip true false) e23
  · exact mixed (h.fail 4 0 3 (by decide) (by decide) (by decide)) e04.sym e34.sym e03 rfl rfl rfl rfl

set_option maxHeartbeats 1000000 in
private lemma slot2 (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (hx : Mark m (gram u 0 3) ∧ Mark M (gram u 1 3) ∧ Mark M (gram u 2 3)) (hy : Possibilities u 4) : False := by
  obtain ⟨e03,e13,e23⟩ := hx
  unfold Possibilities at hy
  rcases hy with ⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩ <;>
    rcases split_edge (h.bound 3 4 (by decide)) with e34|e34|e34|e34
  · exact two (h.shift (p := ![1,4,2,0,3]) (by decide) ![false,false,false,false,false]) e14 e12 e01.sym e13 e24.sym e04.sym e34.sym e02.sym e23 e03
  · exact mixed (h.fail 4 2 3 (by decide) (by decide) (by decide)) e24.sym e34.sym e23 rfl rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact two (h.shift (p := ![2,4,1,0,3]) (by decide) ![false,false,false,false,false]) e24 e12.sym e02.sym e23 e14.sym e04.sym e34.sym e01.sym e13 e03
  · exact mixed (h.fail 4 1 3 (by decide) (by decide) (by decide)) e14.sym e34.sym e13 rfl rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact single (h.shift (p := ![1,2,3,4,0]) (by decide) ![false,false,false,false,false]) e12 e13 e14 e23 e24 e34
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl

set_option maxHeartbeats 1000000 in
private lemma slot3 (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (hx : Mark m (gram u 0 3) ∧ Mark M (gram u 1 3) ∧ Mark P (gram u 2 3)) (hy : Possibilities u 4) : False := by
  obtain ⟨e03,e13,e23⟩ := hx
  unfold Possibilities at hy
  rcases hy with ⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩ <;>
    rcases split_edge (h.bound 3 4 (by decide)) with e34|e34|e34|e34
  · exact oneLarge (h.shift (p := ![1,4,2,3,0]) (by decide) ![false,false,true,false,false]) e14 (e12.flip false true) e13 e01.sym (e24.sym.flip false true) e34.sym e04.sym (e23.flip true false) (e02.sym.flip true false) e03.sym
  · exact path (h.shift (p := ![0,3,4,2,1]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e04 e02 (e34.flip true false) (e23.sym.flip true false) e24.sym
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 4 1 3 (by decide) (by decide) (by decide)) e14.sym e34.sym e13 rfl rfl rfl rfl
  · exact single (h.shift (p := ![0,3,2,4,1]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e02 e04 (e23.sym.flip true false) (e34.flip true false) e24
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact oneLarge (h.shift (p := ![3,4,0,1,2]) (by decide) ![false,false,false,false,true]) e34 e03.sym e13.sym (e23.sym.flip false true) e04.sym e14.sym (e24.sym.flip false true) e01 (e02.flip false true) (e12.flip false true)
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl

set_option maxHeartbeats 1000000 in
private lemma slot4 (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (hx : Mark m (gram u 0 3) ∧ Mark P (gram u 1 3) ∧ Mark M (gram u 2 3)) (hy : Possibilities u 4) : False := by
  obtain ⟨e03,e13,e23⟩ := hx
  unfold Possibilities at hy
  rcases hy with ⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩ <;>
    rcases split_edge (h.bound 3 4 (by decide)) with e34|e34|e34|e34
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 4 2 3 (by decide) (by decide) (by decide)) e24.sym e34.sym e23 rfl rfl rfl rfl
  · exact single (h.shift (p := ![0,3,1,4,2]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e01 e04 (e13.sym.flip true false) (e34.flip true false) e14
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact oneLarge (h.shift (p := ![2,4,1,3,0]) (by decide) ![false,false,true,false,false]) e24 (e12.sym.flip false true) e23 e02.sym (e14.sym.flip false true) e34.sym e04.sym (e13.flip true false) (e01.sym.flip true false) e03.sym
  · exact path (h.shift (p := ![0,3,4,1,2]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e04 e01 (e34.flip true false) (e13.sym.flip true false) e14.sym
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact oneLarge (h.shift (p := ![3,4,0,2,1]) (by decide) ![false,false,false,false,true]) e34 e03.sym e23.sym (e13.sym.flip false true) e04.sym e24.sym (e14.sym.flip false true) e02 (e01.flip false true) (e12.sym.flip false true)
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl

set_option maxHeartbeats 1000000 in
private lemma slot5 (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (hx : Mark m (gram u 0 3) ∧ Mark P (gram u 1 3) ∧ Mark P (gram u 2 3)) (hy : Possibilities u 4) : False := by
  obtain ⟨e03,e13,e23⟩ := hx
  unfold Possibilities at hy
  rcases hy with ⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩|⟨e04,e14,e24⟩ <;>
    rcases split_edge (h.bound 3 4 (by decide)) with e34|e34|e34|e34
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact path (h.shift (p := ![0,3,4,2,1]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e04 e02 (e34.flip true false) (e23.sym.flip true false) e24.sym
  · exact single (h.shift (p := ![0,3,1,4,2]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e01 e04 (e13.sym.flip true false) (e34.flip true false) e14
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact path (h.shift (p := ![0,3,4,1,2]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e04 e01 (e34.flip true false) (e13.sym.flip true false) e14.sym
  · exact single (h.shift (p := ![0,3,2,4,1]) (by decide) ![false,true,false,false,false]) (e03.flip false true) e02 e04 (e23.sym.flip true false) (e34.flip true false) e24
  · exact mixed (h.fail 3 0 4 (by decide) (by decide) (by decide)) e03.sym e34 e04 rfl rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 1 3 4 (by decide) (by decide) (by decide)) e13 e14 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact all_large (h.fail 2 3 4 (by decide) (by decide) (by decide)) e23 e24 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact single (h.shift (p := ![1,2,3,4,0]) (by decide) ![false,false,true,true,false]) e12 (e13.flip false true) (e14.flip false true) (e23.flip false true) (e24.flip false true) (e34.flip true true)
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl
  · exact mixed (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl rfl
  · exact all_small (h.fail 0 3 4 (by decide) (by decide) (by decide)) e03 e04 e34 rfl rfl rfl

lemma impossible (h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))
    (h03 : gram u 0 3 ≤ 0) (h04 : gram u 0 4 ≤ 0) : False := by
  have hx := nextSlot h e01 e02 e12 h03
  have hy : Possibilities u 4 := nextSlot
    (h.shift (p := ![0,1,2,4,3]) (by decide) ![false,false,false,false,false]) e01 e02 e12 h04
  unfold Possibilities at hx
  rcases hx with hx|hx|hx|hx|hx|hx
  · exact slot0 h e01 e02 e12 hx hy
  · exact slot1 h e01 e02 e12 hx hy
  · exact slot2 h e01 e02 e12 hx hy
  · exact slot3 h e01 e02 e12 hx hy
  · exact slot4 h e01 e02 e12 hx hy
  · exact slot5 h e01 e02 e12 hx hy

end RA18.Coherence.Sharp
