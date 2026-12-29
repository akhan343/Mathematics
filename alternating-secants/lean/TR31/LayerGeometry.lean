module
public import TR31.LayerCheck
public import TR31.ChainGeometry
public import TR31.FourChain

/-! # Soundness of the two-cut certificate with three terminal layers -/
@[expose] public section
noncomputable section
namespace TR31.Layered
open Module Large Orbit
variable {p n a b A B h x y z w t u v D m X Y Z W T H : ℕ}

private lemma clip_hi (m w : ℕ) : w ≤ m ∨ w ≤ clip m w := by
  unfold clip
  split <;> omega

private lemma clip_low (w : ℕ) : w = 1 ∨ w ≤ clip 1 w := by
  unfold clip
  split <;> omega

theorem bound_sound {S : Groups x y z w t h → Space p n}
    (he : ∀ i, finrank ℂ (S i) = six x y z w t h X Y Z W T H i)
    (hb : bound (n.choose p) D m x y z w t h X Y Z W T H) :
    Good S (min (n.choose p) (x*X+y*Y+z*Z+w*W+t*T+h*H)) := by
  simp only [bound,decide_eq_true_eq] at hb
  obtain ⟨hx,hy,hz,hw,ht,hh,hD,hm⟩ := hb
  let f := fun d => six x y z w t h (clip d X) (clip d Y) (clip d Z)
    (clip d W) (clip d T) (clip d H)
  rw [← six_total,← funext he]
  apply layers S (f m) (f 1) (D:=D) (m:=m)
  · rintro (i|i|i|i|i|i) <;> simp only [he,six,Sum.elim_inl,Sum.elim_inr] <;> (have := i.isLt; omega)
  · rintro (i|i|i|i|i|i) <;> simp only [he,f,six,Sum.elim_inl,Sum.elim_inr] <;> apply clip_hi
  · rintro (i|i|i|i|i|i) <;> simp only [he,f,six,Sum.elim_inl,Sum.elim_inr] <;> apply clip_low
  · unfold f
    rwa [six_total]
  · unfold f
    rwa [six_total]

structure Pass (a b A B h u v : ℕ) (r : Split) : Prop where
  ordinary : r.x+r.y=A
  stars : r.z+r.w+2*r.t=B
  large : bound ((a+b-1).choose a) r.D r.m r.x r.y r.z r.w r.t h (a*(b-1)+1) b b 0 1 u
  small : bound ((a+b-1).choose (a-1)) r.D' r.m' r.x r.y r.z r.w r.t h a ((a-1)*b+1) 1 (b+1) (2*b+1) v
  total : min ((a+b).choose a) (wt a b A B h (u+v)) ≤
    min ((a+b-1).choose a) (left a b r.x r.y r.z h u+r.t) +
    min ((a+b-1).choose (a-1)) (right a b r.x r.y r.w r.t h v+r.z)

theorem pass_of_approved {r : Split} (ha : approved a b A B h u v r) : Pass a b A B h u v r := by
  simp only [approved,fast_eq,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := ha
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

variable {r : Split}

theorem Pass.lgood (ha : Pass a b A B h u v r)
    {S : Groups r.x r.y r.z r.w r.t h → Space p n}
    (he : ∀ i, finrank ℂ (S i) = ldim a b u r.x r.y r.z r.w r.t h i)
    (hn : n.choose p = (a+b-1).choose a) :
    Good S (min ((a+b-1).choose a) (left a b r.x r.y r.z h u + r.t)) := by
  have hl := ha.large
  rw [← hn] at hl ⊢
  unfold ldim at he
  have h₀ := bound_sound he hl
  convert h₀ using 2
  unfold left
  ring

theorem Pass.rgood (ha : Pass a b A B h u v r)
    {S : Groups r.x r.y r.z r.w r.t h → Space p n}
    (he : ∀ i, finrank ℂ (S i) = rdim a b v r.x r.y r.z r.w r.t h i)
    (hn : n.choose p = (a+b-1).choose (a-1)) :
    Good S (min ((a+b-1).choose (a-1)) (right a b r.x r.y r.w r.t h v + r.z)) := by
  have hl := ha.small
  rw [← hn] at hl ⊢
  unfold rdim at he
  have h₀ := bound_sound he hl
  convert h₀ using 2
  unfold right
  ring

theorem Pass.second {U S H : Space (p+1) (n+1)}
    (hn : n = p+b)
    (plan : Pass (p+1) b A B h u v r)
    (std : Standard b U S) (grp : ∃ g, Pure (move g H) u v) :
    Good (three A B h U S H) (min ((p+1+b).choose (p+1)) (wt (p+1) b A B h (u+v))) := by
  obtain ⟨⟨gx,hx⟩,⟨gy,hy⟩,⟨gz,hz⟩,⟨gw,hw⟩,⟨gt,gt',ht⟩⟩ := std
  obtain ⟨gh,hh⟩ := grp
  let M := six r.x r.y r.z r.w r.t h (move gx U) (move gy U)
    (move gz S) (move gw S) (move gt S ⊔ move gt' S) (move gh H)
  have hs : ∀ i, Reverse (M i)
      (ldim (p+1) b u r.x r.y r.z r.w r.t h i)
      (rdim (p+1) b v r.x r.y r.z r.w r.t h i) := by
    rintro (i|i|i|i|i|i)
    · exact hx.reverse
    · exact hy.reverse
    · exact hz.reverse
    · exact hw.reverse
    · exact ht
    · exact hh.reverse
  unfold Reverse at hs
  choose X Y hX hY hXi hYi using hs
  have hA := plan.lgood hXi (by rw [show p+1+b-1=n by omega])
  have hB := plan.rgood hYi (by rw [show p+1+b-1=n by omega]; rfl)
  apply ungroup plan.ordinary plan.stars gx gy gz gw gt gt' gh
  exact (reverse_cut hX hY hA hB).mono plan.total

theorem Pass.co_second {U S H : Space (p+1) (n+1)}
    (hn : n = p+b) (hb : 1 ≤ b)
    (plan : Pass b (p+1) A B h u v r)
    (std : CoStandard b U S) (grp : ∃ g, Pure (move g H) v u) :
    Good (three A B h U S H) (min ((b+(p+1)).choose b) (wt b (p+1) A B h (u+v))) := by
  obtain ⟨⟨gx,hx⟩,⟨gy,hy⟩,⟨gz,hz⟩,⟨gw,hw⟩,⟨gt,gt',ht⟩⟩ := std
  obtain ⟨gh,hh⟩ := grp
  let M := six r.x r.y r.z r.w r.t h (move gx U) (move gy U)
    (move gz S) (move gw S) (move gt S ⊔ move gt' S) (move gh H)
  have hs : ∀ i, Forward (M i)
      (rdim b (p+1) v r.x r.y r.z r.w r.t h i)
      (ldim b (p+1) u r.x r.y r.z r.w r.t h i) := by
    rintro (i|i|i|i|i|i)
    · exact hx.forward
    · exact hy.forward
    · exact hz.forward
    · exact hw.forward
    · exact ht
    · exact hh.forward
  unfold Forward at hs
  choose X Y hX hY hXi hYi using hs
  have hA := plan.rgood hXi (by
    rw [show b+(p+1)-1=n by omega]; exact Nat.choose_symm_of_eq_add (by omega))
  have hB := plan.lgood hYi (by
    rw [show b+(p+1)-1=n by omega]; exact Nat.choose_symm_of_eq_add hn)
  apply ungroup plan.ordinary plan.stars gx gy gz gw gt gt' gh
  apply (cut hX hY hA hB).mono
  exact plan.total.trans_eq (Nat.add_comm _ _)


open Transfer (ChainTriple independent_frame standard costandard)
variable {k q s : ℕ}

theorem from_triple (hk : 2 ≤ k) (hq : 6 ≤ q) (hn : n=k+q)
    (tr : ChainTriple k n) {c : Plan} (hc : accepts (k+2) q s c) :
    min (((k+2)+q).choose (k+2)) (s*((k+2)*q+1)) ≤ secRank (k+2) ((k+2)+q) s := by
  simp only [accepts,fast_eq,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he,hl⟩,hr⟩,ht⟩ := hc
  obtain ⟨z,X,Y,hX,hY,nested,grp⟩ := tr
  obtain ⟨u,hu⟩ := independent_frame (show k+2 ≤ n+1 by omega)
  obtain ⟨w,hw⟩ := independent_frame (show k+1 ≤ n+1 by omega)
  have st := standard hu hw (b:=q-1) (by omega) (by omega) (by omega)
  have co := costandard hw hu hn (by omega) (by omega)
  obtain ⟨g,X',F,hX',hF,hx,hf⟩ := nested.peel (by omega)
  have hGX : ∃ g, Pure (move g X) (3*((k+2)*(q-2)+1)-1) (3*(k+2)) :=
    ⟨g,X',F,hx,hf,hX'.width (b:=q-2) (by omega),hF⟩
  have h₁ := (pass_of_approved hl).second (by omega) st hGX
  have h₂ := (pass_of_approved hr).co_second hn (by omega) co grp
  apply ht.trans
  rw [show k+2+q = n+2 by omega]
  exact Orbit.first u w z hX hY h₁ h₂ he

theorem sound {c : Plan} (hp : 4 ≤ p) (hq : 6 ≤ q) (hc : accepts p q s c) :
    min ((p+q).choose p) (s*(p*q+1)) ≤ secRank p (p+q) s := by
  by_cases h : p = 4
  · subst p
    exact from_triple (by omega) hq (by omega) (Transfer.four_chain hq) hc
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ q by omega)
  exact from_triple (by omega) hq (by omega)
    (Transfer.five_chain (k:=k) (d:=d) (by omega) (by omega)) hc

#print axioms sound
end TR31.Layered
