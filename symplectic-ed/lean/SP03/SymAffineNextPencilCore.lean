module
public import SP03.SymAffineHighBeta

/-! Check the sixth-degree multiplication table in the ordered list of
1717 slots. The first 148 are the second invariant times the initial
quintics. The other 1569 are the first invariant times all quintics.
The final 220 slots are precisely the retained sextics. -/
@[expose] public section
namespace SP03.SymAffine.Next.P6
open High High.Dense
open SymHidden (row between)
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

abbrev Table := Array ℕ
abbrev J := Fin 1421
abbrev T := Fin 1569
abbrev L := Fin 1717
abbrev R := Fin 1497
abbrev I := Fin 148

/-- Change the spacing of a row of nonnegative integers to 34 bits. -/
def widen (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (x % (1 <<< b)) + (widen b n (x >>> b) <<< 34)

def shift (c x : ℕ) := x <<< (34*c)
def unitAt (c i : ℕ) := shift i c

def bottom (a z : Table) (j : ℕ) :=
  row z (148+j) == shift 148 (widen 10 1569 (row a j))

def init (y : Table) (i : ℕ) := row y i == unitAt 1 i

def top (a y z : Table) := check 1717 (fun i => row a (894+i)) y (row z)

/-- Add a multiple of the characteristic in each digit before the
subtraction. No borrowing crosses a digit boundary. -/
def compareRow (a b y z c : Table) (i j : ℕ) :=
  agrees 1717
    (contract (row a j) y.toList + mask 1717 (1009*2000000) -
      contract (row b j) z.toList) (row c i)

def difference (y z t c : Table) (i : ℕ) :=
  if i < 894 then compareRow Beta.a2 Beta.a1 y z c i i
  else compareRow Beta.a3 Beta.a1 y t c i (i-894)

def select (x w : Table) (i : ℕ) := if i < 148 then row w i else row x (i-148)

def transformed (x w : Table) (i : ℕ) :=
  unitAt 1008 i + shift 1497 (select x w i)

def inverse (a c x w : Table) := check 1717 (row a) c (transformed x w)
def retained (x : Table) (i : ℕ) := row x (1349+i) == unitAt 1 i
def reduceY (x w : Table) := check 220 (row Beta.a1) x (fun i => row w (148+i))

def uVar (i : ℕ) : Fin 11 := if i<54 then 2 else 1

def uIndex (i : ℕ) := if i < 15 then 654+i else if i < 17 then 659+i
  else if i < 54 then 660+i else 91+i

def vIndex (i : ℕ) := 311+i

def uWord (i : ℕ) :=
  row Words.u i == row Words.low (1569 + uIndex i) + ((uVar i).val+1)
def vWord (i : ℕ) :=
  row Words.v i == row Words.low (1569 + vIndex i) + 2

def uRow (i : ℕ) := row (if i < 54 then Beta.a2 else Beta.a1) (uIndex i)
def vRow (i : ℕ) := row Beta.a1 (vIndex i)

def raw (b : ℕ) (a : Table) (i : ℕ) := widen b 220 (row a i)
def xu (x : Table) := check 220 uRow x (raw 10 SymRank.First.a)
def yu (w : Table) := check 220 uRow w (raw 28 Data.yu)
def xv (x : Table) := check 220 vRow x (raw 10 Data.xv)
def yv (w : Table) := check 220 vRow w (raw 10 Data.yv)

end SP03.SymAffine.Next.P6
