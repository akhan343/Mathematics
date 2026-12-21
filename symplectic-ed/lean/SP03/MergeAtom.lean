module
public import SP03.MergeForm

/-! Polynomial representatives of the tangent and tensor factors before coefficient extraction. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
namespace Form
open Polynomial

theorem value_signed (w : ℤ) : (signed w : R) = radix*(w:R) := by
  rw [signed]
  split
  next h =>
    rw [cast_neg _ (Nat.mod_lt _ (by decide : 0 < md)).le,ZMod.natCast_mod,Nat.cast_mul]
    have e : (w.natAbs : R)=-(w:R) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg h,Int.cast_neg]
    rw [e]; ring
  next h =>
    have e : (w.natAbs : R)=(w:R) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]
    rw [ZMod.natCast_mod,Nat.cast_mul,e]

def pos (w : ℤ) : Form :=
  ⟨signed w,X*C w,1,by simp, by simp [value_signed]⟩

theorem ng (w : ℤ) (h : signed w + 1 ≤ md) :
    ev (-(1+X*C w)) = ((md-1-signed w : ℕ) : R)*ev 1 := by
  rw [Nat.sub_sub,cast_neg _ (by omega),Nat.cast_add,value_signed]; simp

def neg (w : ℤ) : Form :=
  if h : signed w + 1 ≤ md then
    ⟨md-1-signed w,-(1+X*C w),1,by simp,ng w h⟩
  else const (md-1-signed w)

theorem neg_n (w : ℤ) : (neg w).n=md-1-signed w := by
  unfold neg; split <;> rfl

theorem se (w : ℤ) (h : w.natAbs ≤ 256) :
    (series w : R) * ev (1+X*C w) = 1 := by
  have a := Bool.and_eq_true _ _ |>.mp (units h)
  have f : (series w * (1+signed w)) % md=1 := by
    rcases w.eq_nat_or_neg with ⟨n,rfl|rfl⟩
    · exact eq_of_beq (Bool.and_eq_true _ _ |>.mp a.1).2
    · simp only [Int.natAbs_neg,Int.natAbs_natCast] at a
      exact eq_of_beq a.2
  simpa only [map_add,map_one,map_mul,ev_X,ev_C,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    value_signed] using reduce f

def invSeries (w : ℤ) : Form :=
  if h : w.natAbs ≤ 256 then unitFrac (series w) (1+X*C w) (se w h)
  else const (series w)

theorem series_n (w : ℤ) : (invSeries w).n=series w := by
  unfold invSeries; split <;> rfl

theorem series_ok {w : ℤ} (h : w.natAbs ≤ 256) :
    (invSeries w).a = 1 ∧ (invSeries w).b = 1+X*C w := by
  rw [invSeries,dite_eq_left h]; exact ⟨rfl,rfl⟩

def minus (f : Form) : Form :=
  ⟨md-(f.n%md),-f.a,f.b,f.unit,by
    rw [map_neg,f.realizes,cast_neg _ (Nat.mod_lt _ (by decide : 0 < md)).le,ZMod.natCast_mod,
        neg_mul]⟩

def gap (i j : Level) : Form :=
  if i.right == j.right then
    if i.right then invSmall (i.h - j.h) else invSmall (j.h - i.h)
  else
    let a := t * invSeries (i.h+j.h)
    if i.right then a.trim else a.minus

@[simp] theorem plus_n (u v : Form) : (u+v).n=u.n+v.n := rfl
@[simp] theorem times_n (u v : Form) : (u*v).n=u.n*v.n := rfl
@[simp] theorem trim_n (u : Form) : u.trim.n=u.n%md := rfl
@[simp] theorem t_n : t.n=radix := rfl
@[simp] theorem tp_n (k : ℕ) : (tpow k).n=radix^k := rfl
@[simp] theorem zero_n : (0:Form).n=0 := rfl
@[simp] theorem one_n : (1:Form).n=1 := rfl

theorem gap_n (i j : Level) : (gap i j).n=jump i j := by
  simp only [gap,jump]
  split
  · split <;> exact n_small _
  · split <;> simp only [minus,trim_n,times_n,t_n,series_n]

end Form
end

end SP03.Merge
