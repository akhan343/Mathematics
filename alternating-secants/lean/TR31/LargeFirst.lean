module
public import TR31.LargeSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Allocate the first transfer triples by Euclidean division. -/
@[expose] public section
namespace TR31.Large

set_option maxHeartbeats 3500000

private theorem quota {p q s d A B : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hd : 2 ≤ d)
    (hs : 40*(p+q)*d^2 ≤ s*p) (hs' : 40*(p+q)*d^2 ≤ s*q)
    (hA : s*q ≤ A*(p+q)+4*d*(p+q)) (hB : B*(p+q) ≤ s*p+4*d*(p+q))
    (hB' : s*p ≤ B*(p+q)+4*d*(p+q)) :
    B*q ≤ 2*A*p ∧ 14*d^2*(p+(q-1)) ≤ B*(q-1) ∧ 38*d^2 ≤ B := by
  have hn : 0 < p+q := by omega
  have hd2 : 4*d ≤ 2*d^2 := by nlinarith
  have e := Nat.mul_le_mul_right (p+q) hd2
  have b : 38*d^2 ≤ B := by
    apply (Nat.mul_le_mul_right_iff hn).mp
    linarith only [hs,hB',e]
  have tq : 40*(p+q)*d^2*q ≤ s*p*q := Nat.mul_le_mul_right q hs
  have tp : 40*(p+q)*d^2*p ≤ s*q*p := Nat.mul_le_mul_right p hs'
  refine ⟨?_,?_,b⟩
  · apply (Nat.mul_le_mul_right_iff hn).mp
    linarith only [Nat.mul_le_mul_right p hA,Nat.mul_le_mul_right q hB,
      Nat.mul_le_mul_right p e,Nat.mul_le_mul_right q e,tq,tp,Nat.zero_le (s*p*q)]
  · have e' : 5*q ≤ 6*(q-1) := by omega
    apply (Nat.mul_le_mul_right_iff hn).mp
    linarith only [tq,tp,Nat.mul_le_mul_right q hB',Nat.mul_le_mul_right q e,
      Nat.mul_le_mul_left (B*(p+q)) e',
      Nat.mul_le_mul_right (d^2*(p+q)) (show p+(q-1) ≤ p+q by omega),
      Nat.zero_le (p*d^2*(p+q)),Nat.zero_le (q*d^2*(p+q))]

theorem allocate {p q s : ℕ} (hp : 4 ≤ p) (hq : 6 ≤ q)
    (hs : 2*(p+q) ≤ s*p) (hsq : 4*(p*q+1)*(p+q) ≤ s*q)
    (lo : s*(p*q+1) ≤ (p+q).choose p + (p*q+1))
    (hi : (p+q).choose p ≤ s*(p*q+1) + (p*q+1)) :
    ∃ A B h : ℕ, A+B+3*h=s ∧ h ≤ p*q+1 ∧
      s*q ≤ A*(p+q)+4*(p*q+1)*(p+q) ∧ A*(p+q) ≤ s*q+4*(p*q+1)*(p+q) ∧
      s*p ≤ B*(p+q)+3*(p+q) ∧ B*(p+q) ≤ s*p+2*(p+q) ∧
      wt p (q-1) A B h (3*(p*(q-2)+1)-1+3*p) = (p+(q-1)).choose p := by
  let N := p+q
  let d := p*q+1
  let L := (p-1)*(q-1)
  let m := (p+q-1).choose p
  let f := p*(q-1)+1
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hd : 2 ≤ d := by unfold d; nlinarith
  have hn : 0 < N := by unfold N; omega
  have he : f=L+q := by
    unfold L f
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    ring
  have hf : f+p=d := by
    unfold f d
    rw [show p*(q-1)+1+p=p*((q-1)+1)+1 by ring,Nat.sub_add_cancel (by omega)]
  have hdl : d ≤ 2*L := by
    have : 2*(p+q) ≤ p*q+1 := by nlinarith [Nat.mul_le_mul_left p hq,Nat.mul_le_mul_right q hp]
    unfold d at *
    omega
  have hZ : s*f*N = s*d*q+s*p*L := by
    unfold N
    linarith only [congrArg (fun z => s*q*z) hf,
      congrArg (fun z => s*p*z) he]
  have hw : m*N=(p+q).choose p*q := rows_mul p q (by omega)
  have hl : d*q ≤ 2*N*L := by
    have a := Nat.mul_le_mul hdl (show q ≤ N by unfold N; omega)
    linarith only [a]
  change 2*N ≤ s*p at hs
  change 4*d*N ≤ s*q at hsq
  change s*d ≤ _+d at lo
  change _ ≤ s*d+d at hi
  have hx : m ≤ s*f := by
    apply (Nat.mul_le_mul_right_iff hn).mp
    linarith only [hZ,hw,hl,Nat.mul_le_mul_right q hi,Nat.mul_le_mul_right L hs]
  let Z := s*f-m
  let B := Z/L
  let h := Z%L
  have h₀ : B*L+h+m=s*f := by
    rw [show B*L+h=Z by simpa only [B,h,mul_comm] using Nat.div_add_mod Z L]
    exact Nat.sub_add_cancel hx
  have hh : h < L := Nat.mod_lt _ hL
  have h₁ : s*p ≤ B*N+3*N := by
    apply (Nat.mul_le_mul_right_iff hL).mp
    linarith only [hZ,hw,hl,Nat.mul_le_mul_right q hi,congrArg (· * N) h₀,
      Nat.mul_le_mul_right N hh.le]
  have h₂ : B*N ≤ s*p+2*N := by
    apply (Nat.mul_le_mul_right_iff hL).mp
    linarith only [hZ,hw,hl,Nat.mul_le_mul_right q lo,congrArg (· * N) h₀,Nat.zero_le (h*N)]
  have hg : 2*N+3*h*N ≤ 4*d*N := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hb : B+3*h ≤ s := by
    apply (Nat.mul_le_mul_right_iff hn).mp
    unfold N at *
    linarith only [h₂,hg,hsq]
  let A := s-(B+3*h)
  have hA : A+B+3*h=s := by unfold A; omega
  have hAN : A*N+B*N+3*h*N=s*p+s*q := by
    unfold N
    linarith only [congrArg (fun x => x*(p+q)) hA]
  have hsmall : 3*N ≤ 4*d*N := Nat.mul_le_mul_right N (by omega)
  refine ⟨A,B,h,hA,by omega,?_,?_,h₁,h₂,?_⟩
  · change s*q ≤ A*N+4*d*N
    omega
  · change A*N ≤ s*q+4*d*N
    have := Nat.zero_le (3*h*N)
    omega
  · rw [show p+(q-1)=p+q-1 by omega]
    have eq : 3*(p*(q-2)+1)-1+3*p+1=3*f := by
      have : p*(q-2)+p=p*(q-1) := by rw [← Nat.mul_succ,show (q-2).succ=q-1 by omega]
      unfold f
      omega
    change A*f + B*(q-1+1)+_ = m
    rw [Nat.sub_add_cancel (by omega)]
    linarith only [h₀,congrArg (fun z => B*z) he,congrArg (fun z => h*z) eq,
      congrArg (fun z => z*f) hA]

theorem first_exists {p q s : ℕ} (hp : 6 ≤ p) (hpq : p ≤ q)
    (hs : 40*(p+q)*(p*q+1)^2 ≤ s*p)
    (lo : s*(p*q+1) ≤ (p+q).choose p + (p*q+1))
    (hi : (p+q).choose p ≤ s*(p*q+1) + (p*q+1)) :
    Nonempty (First p q s) := by
  have hq : 6 ≤ q := hp.trans hpq
  let d := p*q+1
  have hd : 2 ≤ d := by unfold d; nlinarith
  have ht := hs.trans (Nat.mul_le_mul_left s hpq)
  have hr : 4*d*(p+q) ≤ s*p := by
    change 40*(p+q)*d^2 ≤ s*p at hs
    linarith only [hs,Nat.mul_le_mul_right (p+q) (show 4*d ≤ 40*d^2 by nlinarith),
      show d=p*q+1 from rfl]
  have hj : 3*(p+q) ≤ 4*d*(p+q) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨A,B,h,he,hh,A₀,A₁,b₀,b₁,hx⟩ := allocate (by omega : 4 ≤ p) hq
    (by omega) (hr.trans (Nat.mul_le_mul_left s hpq)) lo hi
  have B₀ : s*p ≤ B*(p+q)+4*d*(p+q) := by omega
  have B₁ : B*(p+q) ≤ s*p+4*d*(p+q) := by omega
  obtain ⟨r₁,r₂,r₃⟩ := quota hp hq hd hs ht A₀ B₁ B₀
  have h' : A*p ≤ 2*B*q ∧ 14*d^2*(q+(p-1)) ≤ A*(p-1) ∧ 38*d^2 ≤ A := by
    apply quota (s:=s) hq hp hd <;> rw [add_comm q p] <;> assumption
  obtain ⟨s₁,s₂,s₃⟩ := h'
  let X := wt p (q-1) A B h (3*(p*(q-2)+1)-1+3*p)
  let Y := wt q (p-1) B A h (0+(3*p+1))
  let m := (p+(q-1)).choose p
  let n := (q+(p-1)).choose q
  have hm : (p+q).choose p = m+n := by
    rw [rows_split p q (by omega)]
    unfold m n
    rw [show p+(q-1)=p+q-1 by omega,show q+(p-1)=p+q-1 by omega]
    congr 1
    apply Nat.choose_symm_of_eq_add
    omega
  have e : 3*(p*(q-2)+1)-1+3*p+1=3*(p*(q-1)+1) := by
    have : p*(q-2)+p=p*(q-1) := by rw [← Nat.mul_succ,show (q-2).succ=q-1 by omega]
    omega
  have f : p*(q-1)+1+p=d := by
    unfold d
    rw [show p*(q-1)+1+p=p*((q-1)+1)+1 by ring,Nat.sub_add_cancel (by omega)]
  have g : q*(p-1)+1+q=d := by
    unfold d
    rw [show q*(p-1)+1+q=q*((p-1)+1)+1 by ring,Nat.sub_add_cancel (by omega),mul_comm q p]
  have hxy : X+Y=s*d := by
    unfold X Y wt
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega),Nat.sub_add_cancel (show 1 ≤ p by omega)]
    linarith only [congrArg (fun z => z*d) he,congrArg (fun z => h*z) e,
      congrArg (fun z => (A+3*h)*z) f,congrArg (fun z => B*z) g]
  change X=m at hx
  change s*d ≤ _+d at lo
  change _ ≤ s*d+d at hi
  have l : Nonempty (Second d p (q-1) A B h (3*(p*(q-2)+1)-1) (3*p)) := by
    apply second_exists hp (by omega) (by omega) hh (by omega) _ r₂ r₃
    · change X ≤ m+d
      omega
    · change m ≤ X+d
      omega
    · rwa [Nat.sub_add_cancel (by omega)]
  have r : Nonempty (Second d q (p-1) B A h 0 (3*p+1)) := by
    apply second_exists hq (by omega) (by omega) hh (by omega) _ s₂ s₃
    · change Y ≤ n+d
      omega
    · change n ≤ Y+d
      omega
    · rwa [Nat.sub_add_cancel (by omega)]
  obtain ⟨l⟩ := l
  obtain ⟨r⟩ := r
  refine ⟨⟨A,B,h,he,l,r,?_⟩⟩
  change min _ (s*d) ≤ min m X + min n Y
  omega

end TR31.Large
