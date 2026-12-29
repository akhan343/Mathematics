module
public import TR31.OrbitCoPlan

/-! # The stopping condition and right-child bound at each repeated cut -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module Large
variable {p b n h A B x y z w t : ℕ}

lemma three_sum (A B h : ℕ) (a b c : ℕ) :
    (∑ i, Sum.elim (fun _ : Fin A => a)
      (Sum.elim (fun _ : Fin B => b) (fun _ : Fin h => c)) i) = A*a+B*b+h*c := by
  simp [Fintype.sum_sum_type,Nat.add_assoc]

lemma chain_stop (hp : 4 ≤ p) (hb : 4 ≤ b) (hn : n=p+b)
    (large : A*(p*b+1)+h*cluster p b+(3*p*b+1)^2 ≤ (p+b).choose p)
    (small : cost p b A B h+b*(3*p*b+1) ≤ (p+b).choose p)
    {T S H : Space p n} (ht : finrank ℂ T = p*b+1)
    (hs : finrank ℂ S = b+1) (hh : finrank ℂ H = cluster p b) :
    Good (three A B h T S H) (cost p b A B h) := by
  let c := fun i => finrank ℂ (three A B h T S H i)
  let d := Sum.elim (fun _ : Fin A => p*b+1) (Sum.elim (fun _ : Fin B => 0)
    (fun _ : Fin h => cluster p b))
  have hd : ∑ i, d i = A*(p*b+1)+h*cluster p b := by
    unfold d
    rw [three_sum,mul_zero,add_zero]
  have he (i) : finrank ℂ (three A B h T S H i) = Sum.elim (fun _ : Fin A => p*b+1)
      (Sum.elim (fun _ : Fin B => b+1) (fun _ : Fin h => cluster p b)) i := by
    rcases i with i|i|i
    · exact ht
    · exact hs
    · exact hh
  have hw : ∑ i, c i = cost p b A B h := by
    simp only [c,he,three_sum,cost,wt]
  have hle : cost p b A B h ≤ n.choose p := by rw [hn]; omega
  rw [← min_eq_right hle,← hw]
  apply layers _ d c (D:=3*p*b+2) (m:=b+1)
  · have hb' := Nat.mul_le_mul_right b hp
    rintro (i|i|i) <;> simp [he,cluster,mul_assoc] <;> omega
  · rintro (i|i|i) <;> simp [he,d]
  · intro i
    exact Or.inr le_rfl
  · rw [hd,hn]
    exact large
  · rw [hw,hn,Nat.add_sub_cancel]
    exact small

lemma chain_right (hp : 4 ≤ p) (hb : 5 ≤ b) (hn : n=p+b-1)
    (large : grouped p b y w t h+((p-1)*b)^2 ≤ (p+b-1).choose (p-1))
    (small : right p b x y w t h (3*p)+(p-1)^2*b ≤ (p+b-1).choose (p-1))
    (total : right p b x y w t h (3*p)+z ≤ (p+b-1).choose (p-1))
    {Y : Groups x y z w t h → Space (p-1) n}
    (hY : ∀ i, finrank ℂ (Y i) = rdim p b (3*p) x y z w t h i) :
    Good Y (right p b x y w t h (3*p)+z) := by
  let d := six x y z w t h 0 ((p-1)*b+1) 0 (b+1) (2*b+1) (3*p)
  let c := six x y z w t h p ((p-1)*b+1) 0 (b+1) (2*b+1) (3*p)
  have hd : ∑ i, d i = grouped p b y w t h := by
    unfold d
    rw [six_total]
    unfold grouped
    ring
  have hc : ∑ i, c i = right p b x y w t h (3*p) := by
    unfold c
    rw [six_total]
    unfold right
    ring
  have hw : ∑ i, finrank ℂ (Y i) = right p b x y w t h (3*p)+z := by
    simp only [hY,rdim,six_total]
    unfold right
    ring
  have ht : right p b x y w t h (3*p)+z ≤ n.choose (p-1) := by rwa [hn]
  rw [← min_eq_right ht,← hw]
  apply layers _ d c (D:=(p-1)*b+1) (m:=p)
  · have hz := Nat.mul_le_mul_right b (show 3 ≤ p-1 by omega)
    have hz' := Nat.mul_le_mul_left (p-1) hb
    rintro (i|i|i|i|i|i) <;> simp [hY,rdim,six] <;> omega
  · rintro (i|i|i|i|i|i) <;> simp [hY,rdim,d,six]; omega
  · rintro (i|i|i|i|i|i) <;> simp [hY,rdim,c,six]
  · rw [hd,hn,Nat.add_sub_cancel]
    exact large
  · rw [hc,hn,Nat.add_sub_cancel,← mul_assoc,← pow_two]
    exact small

lemma cost_sum (hp : 4 ≤ p) (hb : 5 ≤ b) (ordinary : x+y=A) (stars : z+w+2*t=B) :
    cost p b A B h =
      cost p (b-1) x (z+y) h+t+(right p b x y w t h (3*p)+z) := by
  have h0 (b : ℕ) : cluster p b = 3*p*b+2 := by unfold cluster; rw [mul_add,← mul_assoc]; omega
  have h₁ : p*(b-1)+p = p*b := by rw [← mul_add_one,Nat.sub_add_cancel (by omega)]
  have h₂ : (p-1)*b+b = p*b := by rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  unfold cost wt right
  rw [← ordinary,← stars,h0,h0,Nat.sub_add_cancel (show 1≤b by omega),mul_assoc 3 p (b-1)]
  linarith only [congrArg (fun l => x*l) h₁,congrArg (fun l => (3*h)*l) h₁,
    congrArg (fun l => y*l) h₂]

end TR31.Orbit
