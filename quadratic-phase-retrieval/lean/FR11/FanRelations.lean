module
public import FR11.FanCross

/-!
# Support and parity of the recursive product
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X Y : Type}

def All (P : X → Prop) (s : List X) := ∀ x ∈ s, P x

theorem span_all_bd {P : X → Prop} {c : Chain X} (hc : Span (All P) c) :
    Span (All P) (bd c) := by
  apply hc.by_map
  intro s hs
  exact (bd_span s).mono fun _ ht x hx => hs x (ht.2.subset hx)

theorem cross_span {P : X → Prop} {Q : Y → Prop} (d : ℕ) (e : ℤ)
    {a : Chain X} {b : Chain Y} (ha : Span (All P) a) (hb : Span (All Q) b) :
    Span (All (fun p => P p.1 ∧ Q p.2)) (cross d e a b) := by
  induction d generalizing a b e with
  | zero =>
    apply ha.by_map ((cross 0 e).flip b)
    intro s hs
    apply hb.by_map
    intro t ht
    rw [cross_zero]
    split
    · match s,t with
      | [],_ => exact .zero
      | _::_,[] => simp [base]; exact .zero
      | [x],[y] =>
        exact .one (by simp [All,hs _ (List.mem_singleton_self _),ht _ (List.mem_singleton_self _)])
      | _::_::_,_::_ => exact .zero
      | [_],_::_::_ => exact .zero
    · exact .zero
  | succ d ih =>
    apply ha.by_map ((cross (d+1) e).flip b)
    intro s hs
    change Span _ (cross (d+1) e (atom s) b)
    apply hb.by_map
    intro t ht
    cases s with
    | nil => rw [cross_nil_left]; exact .zero
    | cons x s =>
      cases t with
      | nil => rw [cross_nil_right]; exact .zero
      | cons y t =>
        rw [cross_cons]
        have h₁ := ih (-e) (span_all_bd (Span.one hs)) (Span.one ht)
        have h₂ := ih e (Span.one hs) (span_all_bd (Span.one ht))
        apply (h₁.add (h₂.mul e)).coned
        intro u hu z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hs _ List.mem_cons_self,ht _ List.mem_cons_self⟩
        · exact hu z hz

def Clique (R : X → X → Prop) (s : List X) := ∀ x ∈ s, ∀ y ∈ s, R x y

theorem clique_cross {P : X → X → Prop} {Q : Y → Y → Prop} (d : ℕ) (e : ℤ)
    {a : Chain X} {b : Chain Y} (ha : Span (Clique P) a) (hb : Span (Clique Q) b) :
    Span (Clique (fun p q => P p.1 q.1 ∧ Q p.2 q.2)) (cross d e a b) := by
  apply ha.by_map ((cross d e).flip b)
  intro s hs
  change Span _ (cross d e (atom s) b)
  apply hb.by_map
  intro t ht
  have h := cross_span (P := (· ∈ s)) (Q := (· ∈ t)) d e
    (a := atom s) (b := atom t) (.one fun _ h => h) (.one fun _ h => h)
  exact h.mono fun _ hu p hp q hq =>
    ⟨hs _ (hu p hp).1 _ (hu q hq).1, ht _ (hu p hp).2 _ (hu q hq).2⟩

theorem cross_symmetric (d : ℕ) (h : parity d = 1) (a b : Chain X)
    {F : Chain (X × X) →+ ℤ} (hs : ∀ c, F (push Prod.swap c) = F c) :
    F (cross d 1 a b) = F (cross d 1 b a) := by
  have hh := cross_swap d 1 (by norm_num) a b
  rw [← hs (cross d 1 a b), hh]
  simp [h]

theorem cross_even (d : ℕ) (h : parity d = -1) (a : Chain X)
    {F : Chain (X × X) →+ ℤ} (hs : ∀ c, F (push Prod.swap c) = F c) :
    2 ∣ F (cross (d+1) 1 a a) := by
  induction a using chain_induction with
  | zero => simp
  | one s =>
    cases s with
    | nil => simp
    | cons x s =>
      let c := cross d 1 (atom (x::s)) (bd (atom (x::s)))
      have hc : push Prod.swap c = cross d (-1) (bd (atom (x::s))) (atom (x::s)) := by
        unfold c
        rw [cross_swap _ _ (by norm_num),h]
        simp
      have he : cone (x,x) (push Prod.swap c) = push Prod.swap (cone (x,x) c) :=
        (push_cone Prod.swap (x,x) c).symm
      rw [cross_cons, one_smul, ← hc, map_add, he, map_add, hs]
      exact ⟨_,(two_mul _).symm⟩
  | neg a ih => simpa using ih
  | add a b ha hb =>
    simp only [map_add, AddMonoidHom.add_apply]
    rw [cross_symmetric (d+1) (by simp [h]) b a hs]
    omega

end FR11.Fan
