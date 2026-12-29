module
public import TR31.ChainPlan
public import TR31.LargeSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repeated cuts with a positive reserve

The codimension decreases by one per step.  The weight of the surviving
problem falls short of the new capacity by the old reserve plus t.
-/
@[expose] public section
namespace TR31.Large

set_option maxHeartbeats 2600000

variable {p b N T A B h s d K : ℕ}

theorem balance {R : ℕ} (hp : 4 ≤ p) (hb : 5 ≤ b) (ht : p ≤ T)
    (hn : b ≤ N) (hr : 2*p*b*(T+N) ≤ R) :
    ∃ y w t : ℕ, T ≤ t+p ∧ t+w ≤ T+N ∧ 2*t+w ≤ y ∧
      y*((p-1)*(b-1))+w*b+t*(2*b-1)=R := by
  have e : T ≤ R := by
    have H : 1 ≤ 2*p*b := by nlinarith
    exact le_trans (show T ≤ 1*(T+N) by omega)
      ((Nat.mul_le_mul_right _ H).trans hr)
  let u := (R-T)/(b-1)
  let l := T+(R-T)%(b-1)
  have el : T ≤ l ∧ l ≤ T+N := by
    have g := Nat.mod_lt (R-T) (by omega : 0 < b-1)
    unfold l
    omega
  have eu : u*(b-1)+l=R := by
    have a := Nat.div_add_mod (R-T) (b-1)
    rw [mul_comm] at a
    unfold u l
    omega
  have hu : 2*p*l ≤ u := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < b-1)).mp
    have a : 1 ≤ 2*p := by omega
    linarith only [Nat.mul_le_mul_left (2*p*b) el.2,hr,eu,
      congrArg (fun z => 2*p*l*z) (Nat.sub_add_cancel (by omega : 1 ≤ b)),
      Nat.mul_le_mul_right l a]
  let y := (u-2*l+(p-1)-1)/(p-1)
  have eu' : 2*l ≤ u := by nlinarith only [hu,Nat.mul_le_mul_right l hp,Nat.zero_le l]
  have yl : u ≤ y*(p-1)+2*l := by
    have g : u-2*l+(p-1)-1 < (y+1)*(p-1) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < p-1)).mp (Nat.lt_succ_self _)
    rw [add_mul,one_mul] at g
    omega
  have yr : y*(p-1)+2*l < u+(p-1) := by
    have g : y*(p-1) ≤ u-2*l+(p-1)-1 := Nat.div_mul_le_self _ _
    omega
  have ey : 2*l ≤ y := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < p-1)).mp
    linarith only [hu,yl,congrArg (fun z => z*(2*l)) (Nat.sub_add_cancel (by omega : 1 ≤ p))]
  let w := y*(p-1)+2*l-u
  let t := l-w
  have ew : u+w=y*(p-1)+2*l := by unfold w; omega
  have ewt : t+w=l := by unfold t w; omega
  refine ⟨y,w,t,by omega,by omega,by omega,?_⟩
  have b' : b-1+1=b := Nat.sub_add_cancel (by omega)
  have c : 2*b-1=2*(b-1)+1 := by omega
  rw [c]
  linarith only [eu,congrArg (fun z => z*(b-1)) ew,congrArg (fun z => z*(2*(b-1)+1)) ewt,
    congrArg (fun z => z*w) b']

def StepSize (p b s d N T : ℕ) : Prop :=
  (p+b).choose p + b*(2*p*b*(T+N)) ≤ b*((p+b-1).choose (p-1)) ∧
  p*(b*s+d*(3*(p*b+1))+N*(T+N))+((p-1)*b)^2*((p-1)*b) ≤
    p*((p+b-1).choose p)

theorem chain_step (hp : 4 ≤ p) (hb : 5 ≤ b) (hn : b ≤ N) (ht : p ≤ T)
    (size : StepSize p b s d N T)
    (ha : A+B+3*h ≤ s) (hh : h ≤ d)
    (hs : (p-1)^2*b+2*(T+N) ≤ B) (hk : K ≤ N*(T+N))
    (he : cost p b A B h+K=(p+b).choose p) :
    ∃ x y z w t : ℕ, x+y=A ∧ z+w+2*t=B ∧
      T ≤ t+p ∧ t ≤ T+N ∧ B ≤ z+y ∧
      cost p (b-1) x (z+y) h+(K+t)=(p+b-1).choose p ∧
      grouped p b y w t h+((p-1)*b)^2 ≤ (p+b-1).choose (p-1) ∧
      right p b x y w t h (3*p)+(p-1)^2*b ≤ (p+b-1).choose (p-1) ∧
      right p b x y w t h (3*p)+z=(p+b-1).choose (p-1) := by
  let m := (p+b-1).choose (p-1)
  let c := p*(A+3*h)+B
  let L := (p-1)*(b-1)
  obtain ⟨g₁,g₂⟩ := size
  have cl : cluster p b+1=3*(p*b+1) := by unfold cluster; omega
  unfold cost wt at he
  have ec : b*c+(2*h+A+B)+K=(p+b).choose p := by
    unfold c
    linarith only [he,congrArg (fun z => h*z) cl]
  have bound : c+2*p*b*(T+N) ≤ m := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < b)).mp
    unfold m
    linarith only [g₁,ec,Nat.zero_le (2*h+A+B),Nat.zero_le K]
  obtain ⟨y,w,t,ht₁,ht₂,hy,er⟩ := balance hp hb ht hn
    (by omega : 2*p*b*(T+N) ≤ m-c)
  have el : L+b=p*(b-1)+1 := by
    unfold L
    linarith only [congrArg (fun z => z*(b-1)) (Nat.sub_add_cancel (by omega : 1 ≤ p)),
      Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have cl' : cluster p (b-1)+3*p=cluster p b := by
    have : p*(b-1)+p=p*b := by rw [← Nat.mul_succ,show (b-1).succ=b by omega]
    unfold cluster
    omega
  have el' : L+b+p=p*b+1 := by
    have : p*(b-1)+p=p*b := by rw [← Nat.mul_succ,show (b-1).succ=b by omega]
    omega
  have split := rows_split p b (by omega)
  have row : A*L + b*(A+B)+h*cluster p (b-1)+K+c=(p+b-1).choose p+m := by
    unfold c m
    linarith only [he,split,congrArg (fun z => z*A) el',congrArg (fun z => z*h) cl']
  have large : p*y*L+((p-1)*b)^2*L ≤ p*A*L := by
    have g₃ : h*cluster p (b-1) ≤ d*(3*(p*b+1)) := Nat.mul_le_mul hh (by omega)
    have g₄ : y*L+c ≤ m := by
      change y*L+_+_=m-c at er
      omega
    have g₅ : L ≤ (p-1)*b := Nat.mul_le_mul_left _ (by omega)
    linarith only [g₂,Nat.mul_le_mul_left p g₃,Nat.mul_le_mul_left p g₄,
      Nat.mul_le_mul_left (((p-1)*b)^2) g₅,congrArg (fun z => z*p) row,
      Nat.mul_le_mul_left (p*b) (show A+B ≤ s by omega),Nat.mul_le_mul_left p hk]
  have lg : p*y+((p-1)*b)^2 ≤ p*A := by
    rw [← add_mul] at large
    exact (Nat.mul_le_mul_right_iff (show 0 < L from Nat.mul_pos (by omega) (by omega))).mp large
  have ya : y ≤ A := (Nat.mul_le_mul_left_iff (by omega : 0 < p)).mp (by omega)
  let x := A-y
  let z := B-(w+2*t)
  have hx : x+y=A := by unfold x; omega
  have hz : z+w+2*t=B := by unfold z; omega
  have px : ((p-1)*b)^2 ≤ x*p := by
    linarith only [lg,congrArg (fun a => a*p) hx]
  have eq : y*L+w*b+t*(2*b-1)+c=m := by rw [er, Nat.sub_add_cancel (by omega)]
  have te : 2*b-1+1=2*b := by omega
  have res : right p b x y w t h (3*p)+z=m := by
    unfold right
    have ep : (p-1)*b+1=L+p := by
      unfold L
      linarith only [congrArg (fun a => a*(p-1)) (Nat.sub_add_cancel (by omega : 1 ≤ b)),
        Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [ep]
    unfold c at eq
    linarith only [eq,congrArg (fun a => a*p) hx,hz,congrArg (fun a => a*t) te]
  refine ⟨x,y,z,w,t,hx,hz,ht₁,by omega,by omega,?_,?_,?_,res⟩
  · unfold cost wt
    rw [Nat.sub_add_cancel (by omega)]
    linarith only [row,eq,congrArg (fun a => a*x) el,congrArg (fun a => a*(L+b)) hx,
      congrArg (fun a => a*b) hz,congrArg (fun a => a*t) te]
  · unfold grouped
    unfold right at res
    change _ ≤ m
    omega
  · change _ ≤ m
    omega

end TR31.Large
