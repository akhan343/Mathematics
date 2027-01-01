module

public import MF31.Side

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

def endpt (b : Bool) := if b then hi else lo
def alt : List (Axis m) → Bool → ℕ → Co m → Co m
  | [], _, k, f => if k = 0 then f else 0
  | _::_, _, 0, f => f
  | i::l, b, k+1, f => fun c =>
      alt l b (k+1) f c + alt l (!b) k f (tr i (endpt b) c)

def along (l : List (Axis m)) (f : Co m) (c : Cell m) := (l.map (fun i => d i f c)).sum

variable {l : List (Axis m)} {i : Axis m}
@[simp] theorem alt_zero (l : List (Axis m)) (b : Bool) (f : Co m) : alt l b 0 f = f := by
  cases l <;> simp [alt]

theorem alt_large (l : List (Axis m)) (b : Bool) (k : ℕ) (hk : l.length < k) (f : Co m) :
    alt l b k f = 0 := by
  induction l generalizing b k with
  | nil => simp [alt,show k ≠ 0 by simpa using hk.ne']
  | cons i l ih =>
    simp only [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      funext c
      rw [alt,ih b (k+1) (by omega),ih (!b) k (by omega)]
      simp

theorem alt_add (l : List (Axis m)) (b : Bool) (k : ℕ) (f g : Co m) :
    alt l b k (f+g) = alt l b k f + alt l b k g := by
  induction l generalizing b k with
  | nil => simp only [alt]; split <;> simp
  | cons i l ih =>
    cases k with
    | zero => simp
    | succ k =>
      funext c
      simp only [alt, ih, Pi.add_apply]
      ac_rfl

theorem alt_tr (hn : i ∉ l) (b : Bool) (k : ℕ) (f : Co m) (g : Seg → Seg) :
    alt l b k (f ∘ tr i g) = alt l b k f ∘ tr i g := by
  induction l generalizing b k with
  | nil => funext c; simp only [alt,comp_apply]; split <;> rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hn
    cases k with
    | zero => simp
    | succ k =>
      funext c
      simp only [alt,ih hn.2,comp_apply,tr_comm hn.1]

theorem alt_d (hn : i ∉ l) (b : Bool) (k : ℕ) (f : Co m) :
    alt l b k (d i f) = d i (alt l b k f) := by
  change alt l b k (f ∘ tr i lo + f ∘ tr i hi) = _
  rw [alt_add,alt_tr hn,alt_tr hn]
  rfl

theorem d_endpt (b : Bool) (f : Co m) (i : Axis m) (c : Cell m) :
    d i f c = f (tr i (endpt b) c) + f (tr i (endpt (!b)) c) := by
  cases b <;> simp [d,endpt,add_comm]

theorem d_twice (b : Bool) (f : Co m) (i : Axis m) (c : Cell m) :
    d i f (tr i (endpt b) c) = 0 := by
  cases b <;> simp [endpt,d,tr,lo,hi,CharTwo.add_self_eq_zero]

theorem alt_boundary (hl : l.Nodup) (b : Bool) (k : ℕ) (f : Co m) :
    alt l b k (along l f) = alt l b (k+1) f + alt l (!b) (k+1) f := by
  induction l generalizing b k with
  | nil =>
    funext c
    simp only [alt,Nat.succ_ne_zero,ite_false]
    split <;> simp [along]
  | cons i l ih =>
    obtain ⟨h,hl⟩ := List.nodup_cons.mp hl
    have eq : along (i::l) f = d i f + along l f := by funext c; simp [along]
    funext c
    cases k with
    | zero =>
      rw [alt_zero,eq,Pi.add_apply,d_endpt b,← alt_zero l b (along l f),ih hl]
      simp only [Pi.add_apply,alt,alt_zero,Bool.not_not]
      ac_rfl
    | succ k =>
      rw [alt,eq,alt_add,alt_add,alt_d h,alt_d h,ih hl,ih hl]
      simp only [Pi.add_apply,d_twice,alt,Bool.not_not]
      rw [d_endpt b]
      grind

theorem alt_flip (hy : ∀ i ∈ l, Y i) (b : Bool) (k : ℕ) (f : Co m) :
    alt l b k (f ∘ flipC) = alt l (!b) k f ∘ flipC := by
  induction l generalizing b k with
  | nil => funext c; simp only [alt,comp_apply]; split <;> rfl
  | cons i l ih =>
    simp only [List.forall_mem_cons] at hy
    cases k with
    | zero => simp
    | succ k =>
      have e (c : Cell m) : flipC (tr i (endpt b) c) = tr i (endpt (!b)) (flipC c) := by
        have ee := flip_tr c i (endpt b) (endpt (!b)) (by cases b <;> intro <;> rfl)
        simp only [show i.val < m from hy.1,ite_true] at ee
        exact ee
      funext c
      simp only [alt,ih hy.2,comp_apply,e]

end
end MF31.Cube
