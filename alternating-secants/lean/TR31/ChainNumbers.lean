module
public import TR31.ChainStep
public import TR31.LargeFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sufficient numerical conditions for repeated cuts
-/
@[expose] public section
namespace TR31.Large

set_option maxHeartbeats 3300000
variable {p q N T A B h s d : ℕ}

def Sweep (p q s T : ℕ) : Prop :=
  p ≤ T ∧ (p-1)^2*(p+q)+2*(T+(p+q)) ≤ (3*p+1)^2*(p+q) ∧
  ∀ b, 4 ≤ b → b ≤ q-1 → b*(3*p*b+1) ≤ (q-1-b)*(T-p) ∨
    (5 ≤ b ∧ StepSize p b s (p*q+1) (p+q) T)

theorem sweep_left (hp : 4 ≤ p) (hq : 6 ≤ q)
    (ha : A+B+3*h=s) (hh : h ≤ p*q+1)
    (hs : (3*p+1)^2*(p+q) ≤ B)
    (he : cost p (q-1) A B h=(p+(q-1)).choose p)
    (sw : Sweep p q s T) : Chain p h (q-1) A B := by
  obtain ⟨ht,hB,hc⟩ := sw
  let N := p+q
  suffices ∀ b A B K, 4 ≤ b → b ≤ q-1 → A+B+3*h ≤ s →
      (3*p+1)^2*N ≤ B → (q-1-b)*(T-p) ≤ K → K ≤ (q-1-b)*(T+N) →
      cost p b A B h+K=(p+b).choose p → Chain p h b A B by
    exact this _ A B 0 (by omega) le_rfl ha.le hs (by simp) (Nat.zero_le _) (by simpa)
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro A B K hb hn hA hBs hk hl he'
    have hnb : b ≤ N := by unfold N; omega
    rcases hc b hb hn with stop|⟨h₅,hsize⟩
    · refine Chain.stop hb ?_ (by omega)
      have e : (3*p*b+1)^2 ≤ B*(b+1) := by
        have t : 3*p*b+1 ≤ (3*p+1)*b := by nlinarith
        have a := Nat.mul_le_mul hnb (Nat.le_succ b)
        linarith only [Nat.pow_le_pow_left t 2,Nat.mul_le_mul_right (b+1) hBs,
          Nat.mul_le_mul_left ((3*p+1)^2) a]
      unfold cost wt at he'
      omega
    · have bs : (p-1)^2*b+2*(T+N) ≤ B :=
        (Nat.add_le_add (Nat.mul_le_mul_left _ hnb) (Nat.le_refl _)).trans (hB.trans hBs)
      have fK : K ≤ N*(T+N) :=
        hl.trans (Nat.mul_le_mul_right _ (by unfold N; omega))
      obtain ⟨x,y,z,w,t,hx,hz,lt,ut,zy,e,h₁,h₂,h₃⟩ :=
        chain_step hp h₅ hnb ht hsize hA hh bs fK he'
      refine .step h₅ hx hz (by omega) h₁ h₂ h₃.le ?_
      apply ih (b-1) (by omega) x (z+y) (K+t) (by omega) (by omega) (by omega) (by omega)
      · rw [show q-1-(b-1)=q-1-b+1 by omega,add_mul,one_mul]
        omega
      · rw [show q-1-(b-1)=q-1-b+1 by omega,add_mul,one_mul]
        omega
      · rwa [show p+(b-1)=p+b-1 by omega]

def Side (p q A B d : ℕ) : Prop :=
  (A+3*p*((q-1)*(p-1))+d)*(p-1) + p^2 ≤ (q+(p-1)-1).choose q ∧
  (q+(p-1)-1).choose q + 2*p^2 ≤ B ∧
  A*((q-1)*(p-1)+1)+((q-1)*(p-1))^2 ≤ (q+(p-1)-1).choose (q-1)

theorem side_right (hp : 4 ≤ p) (hq : 6 ≤ q) (hs : Side p q A B d)
    (hi : wt q (p-1) A B h (3*p+1) ≤ (q+(p-1)).choose q + d) :
    Nonempty (CoPlan p q A B h) := by
  let m := (q+(p-1)-1).choose q
  let a := p-1
  let k := (p-2)^2
  let Z := (m-k)/a
  let t := k+(m-k)%a
  obtain ⟨lo,lb,lg⟩ := hs
  change (A+3*p*((q-1)*(p-1))+d)*a + p^2 ≤ m at lo
  have ha : 0 < a := by unfold a; omega
  have hk : k+a ≤ p^2 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
    unfold k a
    rw [show 4+x-2=2+x by omega,show 4+x-1=3+x by omega]
    nlinarith
  have et : k ≤ t ∧ t ≤ p^2 := by
    have r := Nat.mod_lt (m-k) ha
    unfold t
    omega
  have ez : Z*a+t=m := by
    have e := Nat.div_add_mod (m-k) a
    rw [mul_comm] at e
    unfold Z t
    omega
  have gz : A+3*p*((q-1)*(p-1))+d ≤ Z := by
    apply (Nat.mul_le_mul_right_iff ha).mp
    omega
  have zb : Z ≤ m := by
    have := Nat.mul_le_mul_left Z (show 1 ≤ a by omega)
    omega
  let z := Z-A
  have zA : z+A=Z := by unfold z; omega
  let w := B-(z+2*t)
  change m+_ ≤ B at lb
  have ew : z+w+2*t=B := by unfold w; omega
  let r := right q (p-1) 0 A w t h (3*p+1)
  let n := (q+(p-1)-1).choose (q-1)
  have e : m+(r+z)=wt q (p-1) A B h (3*p+1) := by
    unfold r right wt
    rw [← ez,← zA,← ew]
    unfold a
    linarith only [congrArg (fun j => j*(p-1)*A) (Nat.sub_add_cancel (by omega : 1 ≤ q))]
  have split : (q+(p-1)).choose q=m+n := rows_split q (p-1) (by omega)
  refine ⟨⟨z,w,t,ew,?_,lg,?_,?_⟩⟩
  · change (z+A)*a+k ≤ m
    rw [zA]
    omega
  · change r+_ ≤ n
    omega
  · change _ ≤ min m ((z+A)*a+t) + min n (r+z)
    rw [zA,ez]
    omega

structure Bounds (p q s : ℕ) : Prop where
  floor : (3*p+1)^2*(p+q)*(p+q)+3*(p+q) ≤ s*p
  cover : 4*(p*q+1)*(p+q) ≤ s*q
  side : ∀ A B, s*q ≤ A*(p+q)+4*(p*q+1)*(p+q) → B*(p+q) ≤ s*p+2*(p+q) →
    Side p q B A (p*q+1)
  sweep : ∃ T, Sweep p q s T

theorem chainPlan_exists (hp : 4 ≤ p) (hq : 6 ≤ q) (hs : Bounds p q s)
    (lo : s*(p*q+1) ≤ (p+q).choose p + (p*q+1))
    (hi : (p+q).choose p ≤ s*(p*q+1) + (p*q+1)) :
    Nonempty (ChainPlan p q s) := by
  have hn : 0 < p+q := by omega
  obtain ⟨A,B,h,he,hh,hA,_,hl,hB,hx⟩ := allocate hp hq (by have := hs.floor; omega)
    hs.cover lo hi
  let d := p*q+1
  let X := cost p (q-1) A B h
  let Y := wt q (p-1) B A h (3*p+1)
  let m := (p+(q-1)).choose p
  let n := (q+(p-1)).choose q
  have hm : (p+q).choose p=m+n := by
    rw [rows_split p q (by omega)]
    unfold m n
    rw [show p+(q-1)=p+q-1 by omega,show q+(p-1)=p+q-1 by omega]
    congr 1
    apply Nat.choose_symm_of_eq_add
    omega
  have f : p*(q-1)+1+p=d := by
    unfold d
    rw [show p*(q-1)+1+p=p*((q-1)+1)+1 by ring,Nat.sub_add_cancel (by omega)]
  have g : q*(p-1)+1+q=d := by
    unfold d
    rw [show q*(p-1)+1+q=q*((p-1)+1)+1 by ring,Nat.sub_add_cancel (by omega),mul_comm q p]
  have e : cluster p (q-1)+1=3*(p*(q-1)+1) := by unfold cluster; omega
  have hxy : X+Y=s*d := by
    unfold X cost Y wt
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega),Nat.sub_add_cancel (show 1 ≤ p by omega)]
    linarith only [congrArg (fun z => z*d) he,congrArg (fun z => h*z) e,
      congrArg (fun z => (A+3*h)*z) f,congrArg (fun z => B*z) g]
  have em : X=m := by
    have : p*(q-2)+p=p*(q-1) := by rw [← Nat.mul_succ,show (q-2).succ=q-1 by omega]
    rw [show 3*(p*(q-2)+1)-1+3*p=cluster p (q-1) by unfold cluster; omega] at hx
    exact hx
  change s*d ≤ _+d at lo
  have bg : (3*p+1)^2*(p+q) ≤ B := by
    apply (Nat.mul_le_mul_right_iff hn).mp
    have := hs.floor
    omega
  obtain ⟨T,ht⟩ := hs.sweep
  have l := sweep_left hp hq he hh bg em ht
  obtain ⟨r⟩ := side_right (h:=h) hp hq (hs.side A B hA hB) (by change Y ≤ n+d; omega)
  exact ⟨⟨A,B,h,he,l,r,by change min _ (s*d) ≤ X + min n Y; omega⟩⟩

end TR31.Large
