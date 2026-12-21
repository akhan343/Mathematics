module
public import SP03.FourSplitCensus
public import SP03.FourSplitThirtyTwo

/-! Splitting a free action by a commuting involution. Each exceptional point has one label. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

structure Extra (G R : Type) [AddCommGroup G] [AddAction G R] where
  f : R → R
  twice (x : R) : f (f x)=x
  comm (g : G) (x : R) : f (g +ᵥ x) = g +ᵥ f x
  free (x : R) (g : G) : g +ᵥ x=x → g=0

namespace Extra
variable {G R : Type} [AddCommGroup G] [AddAction G R] (e : Extra G R)
abbrev Tagged (g : G) := {x : R // e.f x = g +ᵥ x}
abbrev Other := {x : R // ¬∃ g : G, e.f x = g +ᵥ x}

theorem uniq (x : R) (g h : G) (a : e.f x=g +ᵥ x) (b : e.f x=h +ᵥ x) : g=h := by
  have k := e.free x (-h+g) (by rw [add_vadd,← a,b,neg_vadd_vadd])
  exact (neg_add_eq_zero.mp k).symm

theorem split_count [Fintype G] [Finite R] :
    Nat.card R=(∑ g : G, Nat.card (e.Tagged g)) + Nat.card e.Other := by
  classical
  let P (x : R) := ∃ g : G, e.f x = g +ᵥ x
  let u (p : Σ g, e.Tagged g) : {x // P x} := ⟨p.2.val,p.1,p.2.property⟩
  have b : Function.Bijective u := by
    constructor
    · rintro ⟨g,x⟩ ⟨h,y⟩ k
      have z : x.val=y.val := congrArg Subtype.val k
      obtain rfl := e.uniq y.val g h (by rw [← z]; exact x.property) y.property
      exact congrArg (Sigma.mk g) (Subtype.ext z)
    rintro ⟨x,g,r⟩
    exact ⟨⟨g,x,r⟩,rfl⟩
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.ofBijective u b),← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P).symm

instance taggedAction (g : G) : AddAction G (e.Tagged g) where
  vadd h x := ⟨h +ᵥ x.val,by rw [e.comm,x.property,← add_vadd,add_comm,add_vadd]⟩
  zero_vadd x := Subtype.ext (zero_vadd G x.val)
  add_vadd k h x := Subtype.ext (add_vadd k h x.val)

abbrev Labels (g : G) := Quotient (AddAction.orbitRel G (e.Tagged g))

theorem count_tag [Fintype G] [Finite R] (g : G) :
    Nat.card (e.Tagged g) = Fintype.card G * Nat.card (e.Labels g) :=
  card_free (fun x h w => e.free x.val h (congrArg Subtype.val w))

def onR (k : G × ZMod 2) (x : R) := k.1 +ᵥ (if k.2=0 then x else e.f x)

theorem closed (k : G × ZMod 2) (x : e.Other) : ¬∃ g : G, e.f (e.onR k x.val)=g +ᵥ e.onR k x.val := by
  rintro ⟨g,h⟩
  rw [onR,e.comm,← add_vadd,add_comm,add_vadd] at h
  have v := congrArg (-k.1 +ᵥ ·) h
  rw [neg_vadd_vadd,neg_vadd_vadd] at v
  split at v
  · exact x.property ⟨g,v⟩
  exact x.property ⟨g,by simpa only [e.comm,e.twice] using congrArg e.f v⟩

theorem comp (k l : G × ZMod 2) (x : R) : e.onR (k+l) x=e.onR k (e.onR l x) := by
  obtain ⟨a,u⟩ := k
  obtain ⟨b,v⟩ := l
  have k : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide +kernel
  rcases k u with rfl|rfl <;> rcases k v with rfl|rfl <;>
    simp [onR,show (1:ZMod 2)+1=0 by decide,add_vadd,e.comm,e.twice]

instance otherAction : AddAction (G × ZMod 2) e.Other where
  vadd k x := ⟨e.onR k x.val,e.closed k x⟩
  zero_vadd x := Subtype.ext (by change e.onR 0 x.val=_; simp [onR])
  add_vadd k h x := Subtype.ext (e.comp k h x.val)

abbrev Unlabeled := Quotient (AddAction.orbitRel (G × ZMod 2) e.Other)

theorem count_other [Fintype G] [Finite R] :
    Nat.card e.Other = Fintype.card (G × ZMod 2) * Nat.card e.Unlabeled := by
  apply card_free
  intro x k h
  have t : e.onR k x.val=x.val := congrArg Subtype.val h
  unfold onR at t
  split at t
  · exact Prod.ext (e.free _ _ t) (by assumption)
  exact (x.property ⟨-k.1,by rw [← t,neg_vadd_vadd]; exact congrArg e.f t⟩).elim
end Extra

end SP03.Triple.FourSplit
end
