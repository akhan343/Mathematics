module
public import Mathlib

/-!
# Ordered simplicial chains on an arbitrary vertex set

The augmented empty simplex makes the cone identity exact in every
degree. Chains are integral, including the signs of permutations.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan

abbrev Chain (X : Type) := FreeAddCommGroup (List X)
variable {X Y Z : Type}

def atom (s : List X) : Chain X := FreeAddCommGroup.of s
def extend {M : Type} [AddCommGroup M] (f : List X → M) : Chain X →+ M :=
  FreeAddCommGroup.lift f

@[simp] theorem extend_atom {M : Type} [AddCommGroup M] (f : List X → M) (s : List X) :
    extend f (atom s) = f s := FreeAddCommGroup.lift_apply_of _ _

def cone (x : X) : Chain X →+ Chain X := extend (fun s => atom (x::s))
def push (f : X → Y) : Chain X →+ Chain Y := extend (fun s => atom (s.map f))

@[simp] theorem cone_atom (x : X) (s : List X) : cone x (atom s) = atom (x::s) :=
  extend_atom _ _
@[simp] theorem push_atom (f : X → Y) (s : List X) : push f (atom s) = atom (s.map f) :=
  extend_atom _ _

theorem chain_induction {P : Chain X → Prop} (c : Chain X)
    (zero : P 0) (one : ∀ s : List X, P (atom s))
    (neg : ∀ c, P c → P (-c)) (add : ∀ c d, P c → P d → P (c+d)) : P c :=
  FreeAddCommGroup.induction_on c zero one (fun _ h => neg _ h) add

theorem push_cone (f : X → Y) (x : X) (c : Chain X) :
    push f (cone x c) = cone (f x) (push f c) := by
  induction c using chain_induction <;> simp_all

theorem push_push (f : X → Y) (g : Y → Z) (c : Chain X) :
    push g (push f c) = push (g ∘ f) c := by
  induction c using chain_induction <;> simp_all

@[simp] theorem push_id (c : Chain X) : push id c = c := by
  induction c using chain_induction <;> simp_all

def faces : List X → Chain X
  | [] => 0
  | x::s => atom s - cone x (faces s)

def bd : Chain X →+ Chain X := extend faces

@[simp] theorem bd_nil : bd (atom ([] : List X)) = 0 := by simp [bd, faces]
@[simp] theorem bd_cons (x : X) (s : List X) :
    bd (atom (x::s)) = atom s - cone x (bd (atom s)) := by simp [bd, faces]

@[simp] theorem bd_cone (x : X) (c : Chain X) :
    bd (cone x c) = c - cone x (bd c) := by
  induction c using chain_induction <;> simp_all <;> abel

@[simp] theorem bd_bd (c : Chain X) : bd (bd c) = 0 := by
  induction c using chain_induction with
  | one s => induction s <;> simp_all
  | _ => simp_all

@[simp] theorem bd_push (f : X → Y) (c : Chain X) :
    bd (push f c) = push f (bd c) := by
  induction c using chain_induction with
  | one s => induction s <;> simp_all [push_cone]
  | _ => simp_all

inductive Span (P : List X → Prop) : Chain X → Prop
  | zero : Span P 0
  | one {s} : P s → Span P (atom s)
  | neg {c} : Span P c → Span P (-c)
  | add {c d} : Span P c → Span P d → Span P (c+d)

namespace Span
variable {P P' : List X → Prop} {Q : List Y → Prop} {a b : Chain X}

theorem sub (ha : Span P a) (hb : Span P b) : Span P (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem mul (ha : Span P a) (z : ℤ) : Span P (z • a) := by
  induction z using Int.induction_on with
  | zero => simpa using (zero (P := P))
  | succ i ih => rw [add_smul, one_smul]; exact ih.add ha
  | pred i ih => rw [sub_smul, one_smul]; exact ih.sub ha

theorem mono (ha : Span P a) (h : ∀ s, P s → P' s) : Span P' a := by
  induction ha with
  | zero => exact zero
  | one e => exact one (h _ e)
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => exact ih.add ih'

theorem by_map (ha : Span P a) (f : Chain X →+ Chain Y)
    (h : ∀ s, P s → Span Q (f (atom s))) : Span Q (f a) := by
  induction ha with
  | zero => rw [map_zero]; exact zero
  | one e => exact h _ e
  | neg _ ih => rw [map_neg]; exact ih.neg
  | add _ _ ih ih' => rw [map_add]; exact ih.add ih'

theorem mapped (ha : Span P a) (f : X → Y)
    (h : ∀ s, P s → Q (s.map f)) : Span Q (push f a) := by
  apply ha.by_map
  intro s hs
  rw [push_atom]
  exact one (h _ hs)

theorem coned (ha : Span P a) (x : X)
    (h : ∀ s, P s → P' (x::s)) : Span P' (cone x a) := by
  apply ha.by_map
  intro s hs
  rw [cone_atom]
  exact one (h _ hs)

theorem eval {M : Type} [AddCommGroup M] (ha : Span P a) (f g : Chain X →+ M)
    (h : ∀ s, P s → f (atom s) = g (atom s)) : f a = g a := by
  induction ha with
  | one e => exact h _ e
  | _ => simp_all

end Span

theorem bd_span (s : List X) :
    Span (fun t => t.length + 1 = s.length ∧ t.Sublist s) (bd (atom s)) := by
  induction s with
  | nil => rw [bd_nil]; exact .zero
  | cons x s ih =>
    rw [bd_cons]
    apply Span.sub
    · exact .one ⟨rfl,(List.Sublist.refl _).cons x⟩
    · exact ih.coned x fun t ht => ⟨by simp [ht.1],ht.2.cons_cons x⟩

def Pure (n : ℕ) (c : Chain X) : Prop := Span (fun s => s.length = n) c

theorem pure_atom (s : List X) : Pure s.length (atom s) := Span.one rfl

theorem Pure.bd {n : ℕ} {c : Chain X} (h : Pure (n+1) c) : Pure n (Fan.bd c) := by
  apply Span.by_map h
  intro s hs
  exact (bd_span s).mono fun t ht => Nat.succ.inj (ht.1.trans hs)

theorem Pure.nil {c : Chain X} (h : Pure 0 c) :
    Span (fun s : List X => s = []) c :=
  Span.mono h fun _ hs => List.length_eq_zero_iff.mp hs

theorem Pure.push {n : ℕ} {c : Chain X} (h : Pure n c) (f : X → Y) :
    Pure n (Fan.push f c) := Span.mapped h f fun _ hs => (by rw [List.length_map]; exact hs)

def parity (n : ℕ) : ℤ := (-1)^n

@[simp] theorem parity_zero : parity 0 = 1 := rfl
@[simp] theorem parity_succ (n : ℕ) : parity (n+1) = -parity n := by simp [parity, pow_succ]
theorem parity_add (n m : ℕ) : parity (n+m) = parity n * parity m := pow_add _ _ _
@[simp] theorem parity_sq (n : ℕ) : parity n * parity n = 1 := by
  induction n <;> simp_all

end FR11.Fan
