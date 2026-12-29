module
public import FR11.FanChains

/-!
# An integral product with strict signed symmetry

Cone the product boundary to the pair of first vertices. This recursive
product has the same boundary and symmetry rules as the shuffle product.
Only the requested output degree is computed. The sign parameter is
minus one to the dimension of the first input.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X Y Z U : Type}

abbrev PairMap (X Y : Type) := Chain X →+ Chain Y →+ Chain (X × Y)

def base : List X → List Y → Chain (X × Y)
  | [x], [y] => atom [(x,y)]
  | _, _ => 0

def step (L R : PairMap X Y) (e : ℤ) : List X → List Y → Chain (X × Y)
  | x::s, y::t => cone (x,y)
    (L (bd (atom (x::s))) (atom (y::t)) + e • R (atom (x::s)) (bd (atom (y::t))))
  | _, _ => 0

def cross : ℕ → ℤ → PairMap X Y
  | 0, e => if e = 1 then extend fun s => extend (base s) else 0
  | d+1, e => extend fun s => extend (step (cross d (-e)) (cross d e) e s)

variable (d : ℕ) (e : ℤ)

@[simp] theorem cross_zero (s : List X) (t : List Y) :
    cross 0 e (atom s) (atom t) = (if e = 1 then base s t else 0) := by by_cases h : e = 1 <;> simp [cross,h]

theorem cross_cons (x : X) (s : List X) (y : Y) (t : List Y) :
    cross (d+1) e (atom (x::s)) (atom (y::t)) =
    cone (x,y) (cross d (-e) (bd (atom (x::s))) (atom (y::t)) +
      e • cross d e (atom (x::s)) (bd (atom (y::t)))) := by
  rw [cross, extend_atom, extend_atom, step]

@[simp] theorem cross_nil_left (b : Chain Y) :
    cross d e (atom ([] : List X)) b = 0 := by
  induction b using chain_induction with
  | one s => by_cases h : e = 1 <;> cases d <;> simp [cross,base,step,h]
  | _ => simp_all

@[simp] theorem cross_nil_right (a : Chain X) :
    cross d e a (atom ([] : List Y)) = 0 := by
  induction a using chain_induction with
  | one s => by_cases h : e = 1 <;> cases d <;> cases s <;> simp [cross,base,step,h]
  | _ => simp_all

def count : Chain X →+ ℤ := extend fun s => if s.length = 1 then 1 else 0

theorem count_bd (a : Chain X) : count (bd a) = 0 := by
  induction a using chain_induction with
  | one s =>
    by_cases h : s.length = 2
    · obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp h
      simp [count]
    · exact (bd_span s).eval count 0 fun t ht => by
        have hne : t.length ≠ 1 := by omega
        simp [count,hne]
  | _ => simp_all

theorem bd_cross_zero (a : Chain X) (b : Chain Y) :
    bd (cross 0 e a b) = ((if e = 1 then 1 else 0 : ℤ) * count a * count b) • atom ([] : List (X × Y)) := by
  induction a using chain_induction with
  | one s =>
    induction b using chain_induction with
    | one t =>
      match s,t with
      | [], _ => simp [count]
      | _, [] => simp [count]
      | [x], [y] => by_cases h : e = 1 <;> simp [base,count,h]
      | x::z::s, y::t => simp [base,count]
      | [x], y::z::t => simp [base,count]
    | _ => simp_all [mul_add, add_smul]
  | _ => simp_all [add_mul, mul_add, add_smul]

theorem bd_cross (a : Chain X) (b : Chain Y) :
    bd (cross (d+1) e a b) = cross d (-e) (bd a) b + e • cross d e a (bd b) := by
  induction d generalizing a b e with
  | zero =>
    induction a using chain_induction with
    | one s =>
      induction b using chain_induction with
      | one t =>
        cases s <;> cases t <;>
          simp only [cross_nil_left, cross_nil_right, bd_nil, map_zero, AddMonoidHom.zero_apply,
            smul_zero, add_zero, zero_add, cross_cons, bd_cone, map_add, map_zsmul,
            bd_cross_zero, count_bd, zero_mul, mul_zero, zero_smul, sub_zero]
      | zero => simp
      | _ => simp_all [smul_add]; abel
    | zero => simp
    | _ => simp_all [smul_add]; abel
  | succ d ih =>
    have cycle (a : Chain X) (b : Chain Y) :
        bd (cross (d+1) (-e) (bd a) b + e • cross (d+1) e a (bd b)) = 0 := by
      rw [map_add, map_zsmul, ih, ih]
      simp
    induction a using chain_induction with
    | one s =>
      induction b using chain_induction with
      | one t =>
        cases s <;> cases t <;>
          simp only [cross_nil_left, cross_nil_right, bd_nil, map_zero, AddMonoidHom.zero_apply,
            smul_zero, add_zero, cross_cons (d+1), bd_cone, cycle, sub_zero]
      | zero => simp
      | _ => simp_all [smul_add]; abel
    | zero => simp
    | _ => simp_all [smul_add]; abel

theorem cross_push (f : X → Z) (g : Y → U) (a : Chain X) (b : Chain Y) :
    cross d e (push f a) (push g b) = push (Prod.map f g) (cross d e a b) := by
  induction d generalizing a b e with
  | zero =>
    induction a using chain_induction with
    | one s =>
      induction b using chain_induction with
      | one t =>
        match s,t with
        | [], _ => simp
        | _, [] => simp
        | [x], [y] => by_cases h : e = 1 <;> simp [base,h]
        | x::z::s, y::t => simp [base]
        | [x], y::z::t => simp [base]
      | _ => simp_all
    | _ => simp_all
  | succ d ih =>
    induction a using chain_induction with
    | one s =>
      induction b using chain_induction with
      | one t =>
        cases s with
        | nil => simp
        | cons x s =>
          cases t with
          | nil => simp
          | cons y t =>
            rw [push_atom, push_atom, List.map_cons, List.map_cons, cross_cons, cross_cons,
              push_cone, (push _).map_add, (push _).map_zsmul, ← ih, ← ih, ← bd_push, ← bd_push,
              push_atom, push_atom, List.map_cons, List.map_cons]
            rfl
      | _ => simp_all
    | _ => simp_all

theorem cross_swap (he : e * e = 1) (a : Chain X) (b : Chain Y) :
    push Prod.swap (cross d e a b) =
      e^(d+1) • cross d (parity d * e) b a := by
  induction d generalizing a b e with
  | zero =>
    induction a using chain_induction with
    | one s =>
      induction b using chain_induction with
      | one t =>
        match s,t with
        | [], _ => simp
        | _, [] => simp
        | [x], [y] => by_cases h : e = 1 <;> simp [base,h]
        | x::z::s, y::t => simp [base]
        | [x], y::z::t => simp [base]
      | _ => simp_all [smul_add]
    | _ => simp_all [smul_add]
  | succ d ih =>
    induction a using chain_induction with
    | one s =>
      induction b using chain_induction with
      | one t =>
        cases s with
        | nil => simp
        | cons x s =>
          cases t with
          | nil => simp
          | cons y t =>
            rw [cross_cons,cross_cons,push_cone,(push _).map_add,(push _).map_zsmul,
              ih _ (by simpa using he), ih _ he]
            rw [← (cone _).map_zsmul]
            congr 1
            simp only [smul_add, smul_smul, parity_succ, neg_mul, mul_neg, neg_neg]
            rw [add_comm]
            congr 2
            all_goals ring_nf
            rw [show e^3 = e by rw [pow_succ,pow_two,he,one_mul],parity]
      | _ => simp_all [smul_add]
    | _ => simp_all [smul_add]

end FR11.Fan
