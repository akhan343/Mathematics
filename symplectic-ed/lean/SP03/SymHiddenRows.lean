module
public import SP03.SymHiddenTransfer

/-! From projected quadratic identities over a characteristic-1009
field to the four cubic lift conditions. Removing a fixed letter from
the cubic columns that contain it recovers the matching quadratic
columns, in exactly their original order. -/
@[expose] public section
noncomputable section
namespace SP03.SymHidden

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false

def remove (m w : ℕ) : Option ℕ :=
  if m=first w then some (second w + 32*third w)
  else if m=second w then some (first w + 32*third w)
  else if m=third w then some (first w + 32*second w)
  else none

def matched (cols : Array ℕ) (d : ℕ) (m : ℕ) :=
  cols.toList.filterMap (remove m) == pairs (d ^^^ tag m)

private theorem match2 : all 21 (matched Cubic2.columns 2) = true := by decide +kernel
private theorem match10 : all 21 (matched Cubic10.columns 10) = true := by decide +kernel
private theorem match18 : all 21 (matched Cubic18.columns 18) = true := by decide +kernel
private theorem match26 : all 21 (matched Cubic26.columns 26) = true := by decide +kernel

theorem bounds {d w : ℕ} (h : w ∈ triples d) :
    first w < 21 ∧ second w < 21 ∧ third w < 21 := by
  obtain ⟨a,ha,e⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,t⟩ := List.mem_flatMap.mp e
  split at t
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp t
    have u := List.mem_range.mp ha
    have v := List.mem_range.mp hb
    have z := List.mem_range.mp (List.mem_filter.mp hc).1
    simp only [first,second,third]
    omega
  · simp at t

theorem array_sum {E : Type} [AddCommMonoid E] (f : ℕ → E) (c : Array ℕ)
    {n : ℕ} (l : c.size=n) :
    ∑ i : Fin n, f (row c i.val) = (c.toList.map f).sum := by
  have e : c.toList.map f = List.ofFn (fun i : Fin n => f (row c i.val)) := by
    apply List.ext_getElem
    · simp [l]
    intro i hi hj
    have k : i < c.size := by simpa using hi
    simp [row,k]
  rw [e,List.sum_ofFn]

variable {K E : Type} [Field K] [CommRing E] [Algebra K E]
variable (f : F →+* K) (y : Fin 21 → E) (S : Submodule K E)

def term (r w : ℕ) := f (twice Data.quadrics r w : F) • pair y w
def quadraticRow (r t : ℕ) := ((pairs t).map (term f y r)).sum
def multiple (r w : ℕ) := f (times Data.quadrics r w : F) • triple y w

private theorem single {r w d : ℕ} (h : w ∈ triples d) :
    multiple f y r w = y (atIndex (r/128)) *
      ((remove (r/128) w).map (term f y (r%128))).getD 0 := by
  obtain ⟨a,b,c⟩ := bounds h
  have p (u v : ℕ) (hu : u < 21) (hv : v < 21) :
      first (u+32*v) = u ∧ second (u+32*v) = v := by
    simp only [first,second]
    omega
  simp only [multiple,triple,pair,times,remove]
  split_ifs with i j k
  · rw [i]
    simp only [Option.map_some,Option.getD_some,term,twice,pair,(p _ _ b c).1,(p _ _ b c).2,mul_smul_comm]
    rw [mul_assoc]
  · rw [j]
    simp only [Option.map_some,Option.getD_some,term,twice,pair,(p _ _ a c).1,(p _ _ a c).2,mul_smul_comm]
    rw [mul_assoc,mul_left_comm]
  · rw [k]
    simp only [Option.map_some,Option.getD_some,term,twice,pair,(p _ _ a b).1,(p _ _ a b).2,mul_smul_comm]
    rw [mul_comm (y (atIndex (third w)))]
  · simp

private theorem multiple_sum {r d : ℕ} {l : List ℕ} (h : ∀ w ∈ l, w ∈ triples d) :
    (l.map (multiple f y r)).sum = y (atIndex (r/128)) *
      ((l.filterMap (remove (r/128))).map (term f y (r%128))).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons,List.sum_cons,single f y (h w (List.mem_cons_self ..)),
      ih (fun u e => h u (List.mem_cons_of_mem w e)),List.filterMap_cons]
    cases remove (r/128) w <;> simp [mul_add]

def RowIdentities : Prop := ∀ r, r < 64 → ∀ t (a : Fin 21), y a * quadraticRow f y r t ∈ S

private theorem selected (h : RowIdentities f y S)
    {d : ℕ} {rows cols : Array ℕ}
    (l : cols.size = 226) (v : cols.toList = triples d)
    (u : all 21 (matched cols d) = true)
    (b : all 226 (fun i => decide (row rows i / 128 < 21 ∧ row rows i % 128 < 64)) = true) :
    Lift f (RingHom.id F) S (triple y) cols
      (minor 226 (times Data.quadrics) rows cols) := by
  refine ⟨minor 226 (times Data.quadrics) rows cols,?_,?_⟩
  · ext; rfl
  intro i
  let r := row rows i.val
  have j : r/128 < 21 ∧ r%128 < 64 := of_decide_eq_true (each b i.val i.isLt)
  have s : cols.toList.filterMap (remove (r/128)) = pairs (d ^^^ tag (r/128)) :=
    beq_iff_eq.mp (each u (r/128) j.1)
  change ∑ k : Fin 226, multiple f y r (row cols k.val) ∈ S
  rw [array_sum _ _ l,multiple_sum f y (d:=d) (fun w e => v ▸ e),s]
  exact h _ j.2 _ _

theorem cubic_rows (h : RowIdentities f y S) : CubicLift f (RingHom.id F) y S :=
  ⟨selected f y S h Cubic2.column_count Cubic2.column_list match2 Cubic2.row_range,
   selected f y S h Cubic10.column_count Cubic10.column_list match10 Cubic10.row_range,
   selected f y S h Cubic18.column_count Cubic18.column_list match18 Cubic18.row_range,
   selected f y S h Cubic26.column_count Cubic26.column_list match26 Cubic26.row_range⟩

#print axioms cubic_rows
end SP03.SymHidden
