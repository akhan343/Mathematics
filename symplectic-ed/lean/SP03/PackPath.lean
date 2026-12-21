module
public import SP03.PackNetwork

/-! Soundness of every grid state including reverse moves and stopping contributions. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

set_option exponentiation.threshold 17000
open Polynomial
noncomputable section

open List

inductive EntryRel : Level × Form → Level × Code → Prop
  | same (l : Level) {a b} (h : Rep a b) : EntryRel (l,a) (l,b)

abbrev SliceRel := Forall₂ EntryRel
abbrev RowRel := Forall₂ SliceRel
abbrev MatRel := Forall₂ RowRel

theorem extend_ok (i : Level) {x y} (a : SliceRel x y) :
    Rep (Form.extend i x) (extend i y) := by
  unfold Form.extend extend
  refine rel_fold a (rep_num 0) ?_
  intro u v s t h e
  cases e with
  | same j b => exact h.add (b.mul (gap_ok j i))

theorem multiply_ok {x y} (a : Rep x y) (Y S p : List ℤ) :
    Rep (Form.multiply x Y S p) (multiply y Y S p) := by
  unfold Form.multiply multiply
  exact same_fold _ a fun _ _ i t => (t.mul (interaction_ok Y S i)).trim

theorem left_ok (Y : List ℤ) {v v' g g' s s'} (a : NodeRel v v')
    (b : MatRel g g') (c : EdgeRel s s') :
    EntryRel (Form.pushL Y v g s) (pushL Y v' g' s') := by
  cases a with
  | same w i term _ _ =>
    cases c with
    | same j first ids h weight =>
      have pred : RowRel (g[j]?.getD []) (g'[j]?.getD []) := rel_get b j .nil
      have d := extend_ok ⟨false,h⟩ (rel_get pred i (.nil : SliceRel [] []))
      unfold Form.pushL pushL
      refine EntryRel.same _ (multiply_ok ((Rep.mul ?_ weight).trim) _ _ _)
      dsimp only
      split
      · refine (d.add ?_).mul (inverse_const h)
        split
        · exact rep_num 0
        · exact term
      · exact d

theorem terminal_ok {l l'} (a : Forall₂ NodeRel l l') (j : ℕ) :
    Rep (((l[j]?).map Form.Node.terminal).getD 0) (((l'[j]?).map Node.terminal).getD 0) := by
  induction a generalizing j with
  | nil => simpa using rep_num 0
  | cons c _ ih =>
    cases j with
    | zero => cases c with
      | same _ _ t _ _ => exact t
    | succ j => exact ih j

theorem right_ok {v v' g g' s s' k k'} (a : NodeRel v v')
    (b : RowRel g g') (c : Forall₂ NodeRel k k') (e : EdgeRel s s') :
    EntryRel (Form.pushR v g k s) (pushR v' g' k' s') := by
  cases a with
  | same w i term _ _ =>
    cases e with
    | same j first ids h weight =>
      have d := extend_ok ⟨true,h⟩ (rel_get b j (.nil : SliceRel [] []))
      unfold Form.pushR pushR
      refine EntryRel.same _ (Rep.mul ?_ weight).trim
      dsimp only
      split
      · refine Rep.mul ?_ (inverse_const h)
        split
        · exact d.add (terminal_ok c j)
        · exact d
      · split
        · exact d.add (terminal_ok c j)
        · exact d

theorem line_ok (Y : List ℤ) {v v' g g' k k'} (a : NodeRel v v') (b : MatRel g g')
    (c : Forall₂ NodeRel k k') :
    RowRel (Form.line Y v g k) (line Y v' g' k') := by
  have u : Forall₂ EdgeRel v.incoming v'.incoming := by cases a; assumption
  induction c with
  | nil => exact .nil
  | @cons x y _ _ h t ih =>
    have o : Forall₂ EdgeRel x.outgoing y.outgoing := by cases h; assumption
    rw [Form.line,line]
    exact .cons (rel_append (rel_maps u (fun _ _ => left_ok Y h b))
      (rel_maps o (fun _ _ => right_ok a ih t))) ih

theorem sum_head {g g'} (b : RowRel g g') :
    Rep ((g.headD []).foldl (fun (x:Form) u => x+u.2) 0)
      ((g'.headD []).foldl (fun (y:Code) u => y+u.2) 0) := by
  have t : SliceRel (g.headD []) (g'.headD []) := by
    cases b with
    | nil => exact .nil
    | cons h _ => exact h
  refine rel_fold t (rep_num 0) ?_
  intro i j x y e u
  cases u with
  | same _ p => exact e.add p

def Related (s : Form.Matrix × Form) (t : Matrix × Code) : Prop :=
  MatRel s.1 t.1 ∧ Rep s.2 t.2

theorem sweep_ok (Y : List ℤ) {k k' s s' v v'} (h : Forall₂ NodeRel k k')
    (t : Related s s') (a : NodeRel v v') :
    Related (Form.sweep Y k s v) (sweep Y k' s' v') := by
  have r := line_ok Y a t.1 h
  refine ⟨.cons r t.1,t.2.add ?_⟩
  cases a with
  | same w i b _ _ =>
    dsimp only [Form.sweep,sweep]
    split
    · exact rep_num 0
    · exact multiply_ok ((sum_head r).mul b).trim _ _ _

theorem grid_ok (x y : Plane) : Rep (Form.grid x y) (grid x y) := by
  have g : Related ((Form.network x).foldl (Form.sweep y.w (Form.network y)) ([],0))
      ((network x).foldl (sweep y.w (network y)) ([],0)) := by
    refine rel_fold (network_ok x) ⟨.nil,rep_num 0⟩ ?_
    intro i j u v
    exact sweep_ok _ (network_ok y)
  exact (((g.2.mul (regular_ok _)).mul (regular_ok _)).mul (chern_ok _ _)).trim

theorem sum_ok {f : ℕ → Form} {g : ℕ → Code} (a : ∀ i, Rep (f i) (g i)) (k : ℕ) :
    Rep (Form.sum f k) (sum g k) := by
  induction k with
  | zero => exact rep_num 0
  | succ k ih => exact ih.add (a k)

theorem function_ok (r : ℕ) : Rep (Form.function r) (function r) := by
  apply sum_ok
  intro i
  have p (j) : Rep (Form.pieces r i j) (pieces r i j) := grid_ok _ _
  exact ((rep_num 2).mul (sum_ok p i)).add (p i)

end
end SP03.Merge.Pack
