module
public import AC11.Glynn
/-! A sign-only specialization of the link cycle in Mira, Hexagon 2612.03295,
with one four-column block and t two-column blocks. -/
@[expose] public section
namespace AC11.Path
open Finset Equiv
noncomputable section

abbrev H := Bool × Bool
abbrev Col (t : ℕ) := H ⊕ (Fin t × Bool)
abbrev Row (t : ℕ) := Bool ⊕ (Fin (t+1) × Bool)
abbrev State (t : ℕ) := (H → Bool) × (Fin t → Bool → Bool)
def size (t : ℕ) := 2*t+4
variable {t : ℕ}

def unpack (t : ℕ) : (Col t → Bool) ≃ State t :=
  (sumArrowEquivProdArrow H (Fin t × Bool) Bool).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))
def rows (t : ℕ) : Fin (size t) ≃ Row t :=
  (Fintype.equivFinOfCardEq (by simp [Row,size]; omega)).symm
def cols (t : ℕ) : Fin (size t) ≃ Col t :=
  (Fintype.equivFinOfCardEq (by simp [Col,H,size]; omega)).symm

def pairT (a : Bool → Bool) : ℤ := bitSign (a true) + bitSign (a false)
def pairX (a : Bool → Bool) : ℤ := bitSign (a true) - bitSign (a false)
def pairedWeight (a : Bool → Bool) : ℤ := bitSign (a true) * bitSign (a false)
def four (a : H → Bool) (f : H → ℤ) := ∑ b, f b * bitSign (a b)
def T (a : H → Bool) := four a (fun _ => 1)
def U (a : H → Bool) := four a (fun b => bitSign b.1)
def V (a : H → Bool) := four a (fun b => bitSign b.2)
def E (a : H → Bool) := four a (fun b => bitSign b.1 * bitSign b.2)

def W (x : State t) := polar x.1 * ∏ j, pairedWeight (x.2 j)
def total (x : State t) := T x.1 + ∑ j, pairT (x.2 j)
def rest (x : State t) := ∑ j, pairX (x.2 j)
def node (x : State t) (p : ℕ) :=
  (if p = 0 then U x.1 else if p = t+1 then V x.1 else 0) +
  ∑ j : Fin t, if p = j.val+1 then pairX (x.2 j) else 0
def base (x : State t) (i : ℕ) :=
  (if i = 0 ∨ i = t then 0 else T x.1) +
  ∑ j : Fin t, if i = j.val+1 ∨ i+1 = j.val+1 then 0 else pairT (x.2 j)

def point (p : ℕ) : Col t → ℤ
  | .inl b => if p = 0 then bitSign b.1 else if p = t+1 then bitSign b.2 else 0
  | .inr (j,b) => if p = j.val+1 then bitSign b else 0
def off (i : ℕ) : Col t → ℤ
  | .inl _ => if i = 0 ∨ i = t then 0 else 1
  | .inr (j,_) => if i = j.val+1 ∨ i+1 = j.val+1 then 0 else 1
def guardRow : Col t → ℤ
  | .inl b => -(bitSign b.1 * bitSign b.2)
  | .inr (_,b) => bitSign b

def entry : Row t → Col t → ℤ
  | .inl true => guardRow
  | .inl false => fun _ => 1
  | .inr (i,b) => fun j => off i.val j + bitSign b * (point i.val j + point (i.val+1) j)
def matrix (t : ℕ) := relabel (rows t) (cols t) entry

theorem signed (ht : 0 < t) : Sign (matrix t) := by
  have hh (i : Row t) (j : Col t) : entry i j = 1 ∨ entry i j = -1 := by
    rcases i with b|⟨i,b⟩
    · cases b
      · simp [entry]
      · rcases j with ⟨u,v⟩|⟨_,u⟩
        · cases u <;> cases v <;> simp [entry,guardRow,bitSign]
        · cases u <;> simp [entry,guardRow,bitSign]
    · rcases j with ⟨u,v⟩|⟨j,u⟩
      · have hi := i.isLt
        by_cases h : i.val = 0
        · simp [entry,off,point,h,ht.ne',Nat.ne_of_lt ht]
          cases b <;> cases u <;> decide
        by_cases hl : i.val = t
        · simp [entry,off,point,hl,ht.ne']
          cases b <;> cases v <;> decide
        simp [entry,off,point,h,hl,show i.val ≠ t+1 by omega]
      · by_cases h : i.val = j.val+1
        · simp [entry,off,point,h]
          cases b <;> cases u <;> decide
        by_cases hl : i.val = j.val
        · simp [entry,off,point,hl]
          cases b <;> cases u <;> decide
        simp [entry,off,point,h,hl]
  exact fun i j => hh _ _

def dot (x : State t) (f : Col t → ℤ) :=
  ∑ j, f j * bitSign ((unpack t).symm x j)

theorem dot_split (x : State t) (f : Col t → ℤ) :
    dot x f = four x.1 (fun b => f (.inl b)) +
      ∑ j, ∑ b, f (.inr (j,b)) * bitSign (x.2 j b) := by
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type (α₁ := Fin t)]
  rfl

theorem dot_point (x : State t) (p : ℕ) : dot x (point p) = node x p := by
  rw [dot_split,node]
  congr 1
  · simp only [point,four,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,U,V]
  · apply sum_congr rfl
    intro j _
    by_cases h : p = j.val+1 <;> simp [point,h,show bitSign true = 1 by decide,show bitSign false = -1 by decide,pairX]; ring

theorem dot_off (x : State t) (i : ℕ) : dot x (off i) = base x i := by
  rw [dot_split,base]
  congr 1
  · simp only [off,T,four,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero]
  · apply sum_congr rfl
    intro j _
    simp [off,pairT]

theorem dot_guard (x : State t) : dot x guardRow = -E x.1 + rest x := by
  rw [dot_split,rest]
  congr 1
  · simp [guardRow,E,four,sum_neg_distrib]
  · apply sum_congr rfl
    intro j _
    simp [guardRow,pairX,show bitSign true = 1 by decide,show bitSign false = -1 by decide]
    ring

theorem dot_total (x : State t) : dot x (fun _ => 1) = total x := by
  simp [dot_split,total,T,pairT]

theorem dot_edge (x : State t) (i : Fin (t+1)) (b : Bool) :
    dot x (entry (.inr (i,b))) =
    base x i + bitSign b * (node x i + node x (i.val+1)) := by
  rw [← dot_off,← dot_point,← dot_point]
  simp only [dot,entry,add_mul,mul_assoc,sum_add_distrib,mul_sum,mul_add]

def link (x : State t) (i : Fin (t+1)) :=
  base x i ^ 2 - (node x i + node x (i.val+1))^2
def mixed (x : State t) (i : Fin (t+1)) := (-2)*node x i * node x (i.val+1)

theorem raw (t : ℕ) :
    (∑ x : State t, W x * (-E x.1 + rest x) * total x * ∏ i, link x i) =
      2^size t * per (matrix t) := by
  rw [matrix,← glynn_relabel]
  apply Fintype.sum_equiv (unpack t).symm
  intro x
  have hw : polar ((unpack t).symm x) = W x := by
    rw [polar,Fintype.prod_sum_type,Fintype.prod_prod_type (α₁ := Fin t)]
    simp only [Fintype.prod_bool]
    rfl
  rw [hw]
  change _ = W x * ∏ i, dot x (entry i)
  have he (i : Fin (t+1)) : (∏ b, dot x (entry (.inr (i,b)))) = link x i := by
    rw [Fintype.prod_bool,dot_edge,dot_edge,link]
    simp only [bitSign,ite_true,Bool.false_eq_true,ite_false]
    ring
  rw [Fintype.prod_sum_type,Fintype.prod_bool,Fintype.prod_prod_type]
  simp only [he]
  simp only [entry,dot_guard,dot_total,mul_assoc]

end
end AC11.Path
