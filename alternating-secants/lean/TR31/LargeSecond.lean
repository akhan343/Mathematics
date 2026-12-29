module
public import TR31.LargePlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer allocation at the second hyperplane cut. -/
@[expose] public section
namespace TR31.Large

set_option maxHeartbeats 2500000

theorem rows_split (a b : ℕ) (ha : 1 ≤ a) :
    (a+b).choose a = (a+b-1).choose a + (a+b-1).choose (a-1) := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ a+b by omega),add_comm] using
    Nat.choose_succ_left (a+b-1) a ha

theorem rows_mul (a b : ℕ) (ha : 1 ≤ a) :
    (a+b-1).choose a * (a+b) = (a+b).choose a * b := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ a+b by omega),Nat.add_sub_cancel_left] using
    Nat.choose_mul_succ_eq (a+b-1) a

variable {a b d A B h u v : ℕ}

private theorem limits (ha : 6 ≤ a) (hb : 5 ≤ b) (hd : 1 ≤ d) (hh : h ≤ d)
    (hu : u+v ≤ 3*d)
    (hA : B*(b+1) ≤ 2*A*a) (hB : 14*d^2*(a+b) ≤ B*b)
    (lo : wt a b A B h (u+v) ≤ (a+b).choose a + d)
    (hi : (a+b).choose a ≤ wt a b A B h (u+v) + d) :
    A*b + h*u + (b+1)*(10*d^2) ≤ (a+b-1).choose a ∧
    (a+b-1).choose a ≤ A*(a*(b-1)+1) + h*u + (b+1)*(10*d^2) := by
  have hn : 0 < a+b := by omega
  have hw := rows_mul a b (by omega)
  have hd2 : d ≤ d^2 := by nlinarith
  have hc : h*(u+v) ≤ 3*d^2 := by
    have := Nat.mul_le_mul hh hu
    nlinarith only [this]
  have e : h*u*(a+b)+d*b ≤ 4*d^2*(a+b)*(b+1) := by
    have e1 := Nat.mul_le_mul (show h*u ≤ 3*d^2 by nlinarith only [hc,Nat.zero_le (h*v)])
      (show a+b ≤ (a+b)*(b+1) by nlinarith)
    have e2 := Nat.mul_le_mul hd2 (show b ≤ (a+b)*(b+1) by nlinarith)
    linarith only [e1,e2]
  unfold wt at lo hi
  constructor
  · apply (Nat.mul_le_mul_right_iff hn).mp
    have t := Nat.mul_le_mul_left (A*b) (show a+b ≤ a*b+1 by
      nlinarith [Nat.mul_le_mul (show 1 ≤ a-1 by omega) (show 1 ≤ b-1 by omega),
        Nat.mul_le_mul_left a hb, Nat.mul_le_mul_right b ha])
    linarith only [hw,Nat.mul_le_mul_right b lo,e,t,Nat.mul_le_mul_right (b+1) hB,
      Nat.zero_le (h*(u+v)*b)]
  · apply (Nat.mul_le_mul_right_iff hn).mp
    have hp : a*(b-1)+1+a=a*b+1 := by
      rw [show a*(b-1)+1+a=a*((b-1)+1)+1 by ring,Nat.sub_add_cancel (by omega)]
    have mul : 2*b+a+b ≤ a*b+1 := by
      nlinarith [Nat.mul_le_mul_left a hb, Nat.mul_le_mul_right b ha]
    have f : (B*(b+1))*b+A*(a*b+1)*b ≤ A*(a*(b-1)+1)*(a+b) := by
      linarith only [Nat.mul_le_mul_right b hA, Nat.mul_le_mul_left (A*a) mul,
        congrArg (fun z => z*(A*(a+b))) hp]
    have g : (h*(u+v)+d)*b ≤ (10*d^2)*(b+1)*(a+b) := by
      have f1 := Nat.mul_le_mul (show h*(u+v)+d ≤ 10*d^2 by omega)
        (show b ≤ (b+1)*(a+b) by nlinarith)
      simpa only [mul_assoc] using f1
    linarith only [hw,f,g,Nat.mul_le_mul_right b hi,Nat.zero_le (h*u*(a+b))]

private theorem natural_ceiling (L z n : ℕ) (hl : 0 < L) (hz : z ≤ n*L) :
    ∃ y, y ≤ n ∧ z ≤ y*L ∧ y*L < z+L := by
  let y := (z+L-1)/L
  have b : y*L ≤ z+L-1 := Nat.div_mul_le_self _ _
  have c : z+L-1 < (y+1)*L :=
    (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self y)
  rw [add_mul,one_mul] at c
  refine ⟨y,?_,by omega,by omega⟩
  by_contra! h
  have g := Nat.mul_le_mul_right L (show n+1 ≤ y by omega)
  rw [add_mul,one_mul] at g
  omega

theorem second_exists (ha : 6 ≤ a) (hb : 5 ≤ b)
    (hd : a*b+1 ≤ d) (hh : h ≤ d) (hu : u+v ≤ 3*d)
    (hA : B*(b+1) ≤ 2*A*a) (hB : 14*d^2*(a+b) ≤ B*b) (hB' : 38*d^2 ≤ B)
    (lo : wt a b A B h (u+v) ≤ (a+b).choose a + d)
    (hi : (a+b).choose a ≤ wt a b A B h (u+v) + d) :
    Nonempty (Second d a b A B h u v) := by
  obtain ⟨l,r⟩ := limits ha hb (by omega : 1 ≤ d) hh hu hA hB lo hi
  let K := 10*d^2
  let L := (a-1)*(b-1)
  let m := (a+b-1).choose a
  let n := (a+b-1).choose (a-1)
  let c := a*(b-1)+1
  have e : c = L+b := by
    unfold c L
    obtain ⟨a',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    ring
  have e' : c+a=a*b+1 := by
    unfold c
    rw [show a*(b-1)+1+a=a*((b-1)+1)+1 by ring,Nat.sub_add_cancel (by omega)]
  have g : L ≤ d := le_trans (Nat.mul_le_mul (Nat.sub_le a 1) (Nat.sub_le b 1)) (by omega)
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  let Z := A*c+h*u+(b+1)*K-m
  have hz : Z+m=A*c+h*u+(b+1)*K := Nat.sub_add_cancel r
  have hz' : Z ≤ A*L := by
    rw [e,mul_add] at hz
    unfold K m at *
    omega
  obtain ⟨y,hy,hy₁,hy₂⟩ := natural_ceiling L Z A hL hz'
  let t := K+(y*L-Z)
  have ht : K ≤ t ∧ t < K+L := by unfold t; omega
  have hd' : d ≤ d^2 := by nlinarith
  have hB₀ : K+2*t ≤ B := by unfold K at *; omega
  let x := A-y
  let w := B-(K+2*t)
  have hx : x+y=A := Nat.sub_add_cancel hy
  have hw : K+w+2*t=B := by unfold w; omega
  have h₀ : left a b x y K h u + t = m := by
    change x*c+(K+y)*b+h*u+t=m
    have hty : t+Z = K+y*L := by unfold t; omega
    linarith only [hz,hty,congrArg (fun z => z*c) hx,congrArg (fun z => y*z) e]
  let R := right a b x y w t h v
  have h₁ : m+(R+K) = wt a b A B h (u+v) := by
    have e'' : (a-1)*b+1+b = a*b+1 := by
      rw [show (a-1)*b+1+b=(a-1+1)*b+1 by ring,Nat.sub_add_cancel (by omega)]
    rw [← h₀,← hx,← hw]
    unfold R right left wt
    change x*c+(K+y)*b+h*u+t+(y*((a-1)*b+1)+x*a+w*(b+1)+t*(2*b+1)+h*v+K)=_
    linarith only [congrArg (fun z => x*z) e',congrArg (fun z => y*z) e'']
  have hM : (a+b).choose a = m+n := rows_split a b (by omega)
  have hs : (3*d)^2 = 9*d^2 := by ring
  refine ⟨⟨x,y,K,w,t,hx,hw,hd,hu,?_,?_,?_⟩⟩
  · change _ ≤ m
    unfold K at *
    omega
  · change R+_ ≤ n
    have : K = 10*d^2 := rfl
    omega
  · change _ ≤ min m _ + min n (R+K)
    rw [h₀,min_self,hM,← h₁]
    omega

end TR31.Large
