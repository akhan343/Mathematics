module
public import FR11.FanRelations

/-!
# Fine fillings by prisms

All chain homotopies here have finite support. No topological degree or
homology theory is assumed.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X Y : Type}

def prismList (f g : X → Y) : List X → Chain Y
  | [] => 0
  | x::s => cone (f x) (push g (atom (x::s)) - prismList f g s)

def prism (f g : X → Y) : Chain X →+ Chain Y := extend (prismList f g)

@[simp] theorem prism_nil (f g : X → Y) : prism f g (atom []) = 0 := by
  simp [prism,prismList]

theorem prism_cons (f g : X → Y) (x : X) (s : List X) :
    prism f g (atom (x::s)) = cone (f x) (push g (atom (x::s)) - prism f g (atom s)) := by
  simp only [prism,extend_atom,prismList]

theorem prism_cone (f g : X → Y) (x : X) (a : Chain X) :
    prism f g (cone x a) = cone (f x) (cone (g x) (push g a) - prism f g a) := by
  induction a using chain_induction with
  | one s => rw [cone_atom,prism_cons,push_atom,push_atom,cone_atom,List.map_cons]
  | zero => simp
  | _ => simp_all; abel

theorem bd_prism (f g : X → Y) (a : Chain X) :
    bd (prism f g a) = push g a - push f a - prism f g (bd a) := by
  induction a using chain_induction with
  | one s =>
    induction s with
    | nil => simp
    | cons x s ih =>
      rw [prism_cons,bd_cone,map_sub,bd_push,ih,bd_cons,(push g).map_sub,(prism f g).map_sub,prism_cone,push_cone]
      simp only [push_atom,List.map_cons,map_sub,cone_atom]
      abel
  | zero => simp
  | _ => simp_all; abel

theorem prism_support (f g : X → Y) (s : List X) :
    Span (All (fun y => ∃ x ∈ s, y = f x ∨ y = g x)) (prism f g (atom s)) := by
  induction s with
  | nil => rw [prism_nil]; exact .zero
  | cons x s ih =>
    let P := fun y => ∃ a ∈ x::s, y = f a ∨ y = g a
    have h₁ : Span (All P) (push g (atom (x::s))) := by
      rw [push_atom]
      apply Span.one
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact ⟨z,hz,Or.inr rfl⟩
    have h₂ : Span (All P) (prism f g (atom s)) := by
      apply ih.mono
      intro u hu y hy
      obtain ⟨z,hz,e⟩ := hu y hy
      exact ⟨z,List.mem_cons_of_mem _ hz,e⟩
    rw [prism_cons]
    apply (h₁.sub h₂).coned
    intro u hu y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x,List.mem_cons_self,Or.inl rfl⟩
    · exact hu _ hy

theorem prism_clique {R : X → X → Prop} {S : Y → Y → Prop} {a : Chain X}
    (ha : Span (Clique R) a) (f g : X → Y)
    (hf : ∀ x y, R x y → ∀ u v,
      (u = f x ∨ u = g x) → (v = f y ∨ v = g y) → S u v) :
    Span (Clique S) (prism f g a) := by
  apply ha.by_map
  intro s hs
  apply (prism_support f g s).mono
  intro t ht u hu v hv
  obtain ⟨x,hx,ex⟩ := ht u hu
  obtain ⟨y,hy,ey⟩ := ht v hv
  exact hf x y (hs x hx y hy) u v ex ey

theorem fill {R : X → X → Prop} {a : Chain X} (ha : Span (Clique R) a) (hz : bd a = 0)
    (S : X → X → Prop) (f : ℕ → X → X) (N : ℕ) (b : X)
    (h₀ : f 0 = id) (hN : f N = fun _ => b) (hb : S b b)
    (hf : ∀ i < N, ∀ x y, R x y → ∀ u v,
      (u = f i x ∨ u = f (i+1) x) → (v = f i y ∨ v = f (i+1) y) → S u v) :
    ∃ c : Chain X, Span (Clique S) c ∧ bd c = a := by
  let q := fun i => prism (f i) (f (i+1)) a
  have hs : Span (Clique S) (∑ i ∈ Finset.range N, q i) := by
    have hq (t : Finset ℕ) (h : t ⊆ Finset.range N) : Span (Clique S) (∑ i ∈ t, q i) := by
      induction t using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact .zero
      | insert i t hi ih =>
        rw [Finset.sum_insert hi]
        exact (prism_clique ha _ _ (hf i (Finset.mem_range.mp (h (Finset.mem_insert_self _ _))))).add
          (ih ((Finset.subset_insert _ _).trans h))
    exact hq _ (Finset.Subset.refl _)
  have ht : Span (All (· = b)) (push (f N) a) := by
    apply ha.mapped
    intro s _ y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    rw [hN]
  have hc : Span (Clique S) (cone b (push (f N) a)) := by
    apply ht.coned
    intro s h x hx y hy
    have e : ∀ z ∈ b::s, z = b := by simp [All] at h ⊢; exact h
    rwa [e _ hx, e _ hy]
  refine ⟨_,hc.sub hs,?_⟩
  have he (i : ℕ) : bd (q i) = push (f (i+1)) a - push (f i) a :=
    by unfold q; rw [bd_prism,hz,map_zero,sub_zero]
  rw [map_sub,bd_cone,bd_push,hz,map_zero,map_zero,sub_zero,map_sum]
  simp_rw [he]
  rw [Finset.sum_range_sub (fun i => push (f i) a),h₀,push_id]
  abel

end FR11.Fan
