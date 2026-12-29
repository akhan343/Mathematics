module
public import FR11.FanSigns
public import FR11.FanCaps

/-!
# Labelled products of fine chains
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X : Type} [AddCommGroup X] {R : X → X → Prop} {m k : ℕ}

structure Labels (R : X → X → Prop) (k : ℕ) where
  f : X × X → ℤ
  swap : ∀ x y, f (x,y) = f (y,x)
  neg : ∀ x y, f (-x,y) = -f (x,y)
  small : ∀ p q, R p.1 q.1 → R p.2 q.2 → f p ≠ -f q
  bound : ∀ p, -(k:ℤ) ≤ f p ∧ f p ≤ k

namespace Labels
variable (L : Labels R k)

theorem neg_right (x y : X) : L.f (x,-y) = -L.f (x,y) := by
  rw [L.swap,L.neg,L.swap y x]

def P (d : ℕ) : Chain (X × X) →+ ℤ := (north d).comp (push L.f)
def Q (d : ℕ) : Chain (X × X) →+ ℤ := (south d).comp (push L.f)
def D (d : ℕ) : Chain (X × X) →+ ℤ := (full d).comp (push L.f)

theorem D_eq (d : ℕ) (a : Chain (X × X)) : L.D d a = L.P d a + parity d * L.Q d a :=
  full_apply _ _

theorem swapped (a : Chain (X × X)) :
    push L.f (push Prod.swap a) = push L.f a := by
  have he : L.f ∘ Prod.swap = L.f := by funext p; exact L.swap _ _
  rw [push_push,he]

theorem P_swap (d : ℕ) (a : Chain (X × X)) : L.P d (push Prod.swap a) = L.P d a := by
  rw [P,AddMonoidHom.comp_apply,L.swapped]; rfl

theorem Q_swap (d : ℕ) (a : Chain (X × X)) : L.Q d (push Prod.swap a) = L.Q d a := by
  rw [Q,AddMonoidHom.comp_apply,L.swapped]; rfl

theorem left (d : ℕ) (e : ℤ) (a b : Chain X) :
    push L.f (cross d e (push Neg.neg a) b) =
      push Neg.neg (push L.f (cross d e a b)) := by
  have he : L.f ∘ Prod.map Neg.neg id = Neg.neg ∘ L.f := by funext p; exact L.neg _ _
  have h := cross_push d e Neg.neg id a b
  rw [push_id] at h
  rw [h,push_push,push_push,he]

theorem right (d : ℕ) (e : ℤ) (a b : Chain X) :
    push L.f (cross d e a (push Neg.neg b)) =
      push Neg.neg (push L.f (cross d e a b)) := by
  have he : L.f ∘ Prod.map id Neg.neg = Neg.neg ∘ L.f := by
    funext p
    exact L.neg_right _ _
  have h := cross_push d e id Neg.neg a b
  rw [push_id] at h
  rw [h,push_push,push_push,he]

theorem P_left (d : ℕ) (e : ℤ) (a b : Chain X) :
    L.P d (cross d e (push Neg.neg a) b) = L.Q d (cross d e a b) := by
  rw [P,AddMonoidHom.comp_apply,L.left]; rfl

theorem P_right (d : ℕ) (e : ℤ) (a b : Chain X) :
    L.P d (cross d e a (push Neg.neg b)) = L.Q d (cross d e a b) := by
  rw [P,AddMonoidHom.comp_apply,L.right]; rfl

theorem P_both (d : ℕ) (e : ℤ) (a b : Chain X) :
    L.P d (cross d e (push Neg.neg a) (push Neg.neg b)) = L.P d (cross d e a b) := by
  have h : (Neg.neg : ℤ → ℤ) ∘ Neg.neg = id := by funext; simp
  rw [P,AddMonoidHom.comp_apply,L.left,L.right,push_push _ _ (push L.f _),h,push_id]
  rfl

theorem P_cycle_left (d : ℕ) (e : ℤ) (a b : Chain X) (r : ℕ) :
    L.P d (cross d e (cycle r a) b) =
      L.P d (cross d e a b) - parity r * L.Q d (cross d e a b) := by
  rw [cycle,map_sub,AddMonoidHom.sub_apply,map_zsmul,AddMonoidHom.smul_apply,
    map_sub,map_zsmul,L.P_left]
  simp

theorem P_cycle_right (d : ℕ) (e : ℤ) (a b : Chain X) (r : ℕ) :
    L.P d (cross d e a (cycle r b)) =
      L.P d (cross d e a b) - parity r * L.Q d (cross d e a b) := by
  rw [cycle,map_sub,map_zsmul,map_sub,map_zsmul,L.P_right]
  simp

theorem P_cycle_sq (d : ℕ) (a : Chain X) (r : ℕ) (hr : parity r = 1) :
    L.P d (cross d 1 (cycle r a) (cycle r a)) =
      2 * (L.P d (cross d 1 a a) - L.Q d (cross d 1 a a)) := by
  simp only [cycle,hr,one_smul,map_sub,AddMonoidHom.sub_apply,L.P_both]
  rw [L.P_left,L.P_right]
  ring

theorem compatible {a b : Chain X} (ha : Span (Clique R) a) (hb : Span (Clique R) b)
    (d : ℕ) (e : ℤ) : Span Compatible (push L.f (cross d e a b)) := by
  apply (clique_cross d e ha hb).mapped
  intro s hs i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  exact L.small _ _ (hs _ hx _ hy).1 (hs _ hx _ hy).2

theorem step {a b : Chain X} (ha : Span (Clique R) a) (hb : Span (Clique R) b)
    (d : ℕ) (e : ℤ) :
    L.D (d+1) (cross (d+1) e a b) = L.P d (cross d (-e) (bd a) b) +
      e * L.P d (cross d e a (bd b)) := by
  rw [D,AddMonoidHom.comp_apply,full_step d (L.compatible ha hb _ _),bd_push,bd_cross]
  change L.P d _ = _
  rw [map_add,map_zsmul]
  simp

theorem saturated {a b : Chain X} (ha : Span (Clique R) a) (hb : Span (Clique R) b)
    {d : ℕ} (h : k ≤ d) (e : ℤ) :
    L.P d (cross d e a b) = 0 ∧ L.Q d (cross d e a b) = 0 := by
  let T := push L.f (cross d e a b)
  have hs : Span (fun s => Compatible s ∧ Bounded d s) T := by
    apply (clique_cross d e ha hb).mapped
    intro s hu
    constructor
    · intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
      exact L.small _ _ (hu _ hx _ hy).1 (hu _ hx _ hy).2
    · intro i hi
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      have := L.bound x
      omega
  refine ⟨north_vanish d hs, north_vanish d ?_⟩
  apply hs.mapped
  intro s hu
  refine ⟨hu.1.neg,?_⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have := hu.2 x hx
  omega

end Labels
end FR11.Fan
