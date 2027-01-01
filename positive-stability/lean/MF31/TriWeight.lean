module
public import MF31.TriPerm
@[expose] public section
namespace MF31.Cube.Ternary
noncomputable section
open Function
variable {m : ℕ}

def cmp (i j : Axis m) : K := if i < j then 1 else if j < i then -1 else 0
def orient : Test m
  | [] => 1
  | i::l => (l.map (cmp i)).prod * orient l

theorem orient_alt (m : ℕ) : Alt (orient (m:=m)) := by
  intro a b i j
  induction a with
  | nil =>
    have e : cmp i j = -cmp j i := by rcases lt_trichotomy i j with h|h|h <;> simp [cmp,h] <;> grind
    simp only [List.nil_append,orient,List.map_cons,List.prod_cons,e]
    ring
  | cons k a ih =>
    simp only [List.cons_append,orient,List.map_append,List.map_cons,List.prod_append,
      List.prod_cons,ih]
    ring

theorem orient_ne (l : List (Axis m)) (hl : l.Nodup) : orient l ≠ 0 := by
  induction l with
  | nil => simp [orient]
  | cons i l ih =>
    obtain ⟨h,h'⟩ := List.nodup_cons.mp hl
    rw [orient]
    refine mul_ne_zero ?_ (ih h')
    apply List.prod_ne_zero
    intro e
    obtain ⟨j,hj,he⟩ := List.mem_map.mp e
    have hn : i ≠ j := fun eq => h (eq ▸ hj)
    rcases lt_or_gt_of_ne hn with hs|hs <;> simp [cmp,hs,not_lt.mpr hs.le] at he

variable (τ : Equiv.Perm (Axis m)) (a : Axis m)

def triple (l : List (Axis m)) : K :=
  orient l * orient (l.map τ) * orient ((l.map τ).map τ)

theorem triple_alt : Alt (triple τ) := by
  intro u v i j
  simp only [triple,List.map_append,List.map_cons,orient_alt m u v i j,
    orient_alt m (u.map τ) (v.map τ) (τ i) (τ j),
    orient_alt m ((u.map τ).map τ) ((v.map τ).map τ) (τ (τ i)) (τ (τ j))]
  ring

theorem triple_inv (ht : τ^3 = 1) (l : List (Axis m)) : triple τ (l.map τ) = triple τ l := by
  have h : ((l.map τ).map τ).map τ = l := by
    have he : (τ ∘ τ ∘ τ) = id := funext fun i => by
      change (τ^3) i = i
      rw [ht]; rfl
    simp only [List.map_map,he,List.map_id]
  rw [triple,triple,h]
  ring

def hit (i : Axis m) : Prop := i = a ∨ τ i = a ∨ τ (τ i) = a

open scoped Classical in
def mark : Test m
  | [] => 0
  | i::l => if hit τ a i then if i = a then 1 else 0 else mark l

def part (l : List (Axis m)) := triple τ l * mark τ a l
def wt := part τ a + pull τ (part τ a) + pull τ (pull τ (part τ a))

open scoped Classical in
theorem mark_total (ht : τ^3 = 1) (ha : τ a ≠ a) (l : List (Axis m)) :
    mark τ a l + mark τ a (l.map τ) + mark τ a ((l.map τ).map τ) =
      if ∃ i ∈ l, hit τ a i then 1 else 0 := by
  have h (i : Axis m) : τ (τ (τ i)) = i := by
    change (τ^3) i = i
    rw [ht]; rfl
  induction l with
  | nil => simp [mark]
  | cons i l ih =>
    have he (i : Axis m) : hit τ a (τ i) ↔ hit τ a i := by unfold hit;rw [h];tauto
    have mem : (∃ j ∈ i::l, hit τ a j) ↔ hit τ a i ∨ ∃ j ∈ l, hit τ a j := by simp
    simp only [List.map_cons,mark,he,mem]
    by_cases hi : hit τ a i
    · simp only [hi,↓reduceIte,true_or]
      unfold hit at hi
      have ha' : τ (τ a) ≠ a := fun e => ha ((congrArg τ e).symm.trans (h a))
      split_ifs <;> simp
      all_goals grind
    simpa [hi] using ih
open scoped Classical in
theorem wt_val (ht : τ^3 = 1) (ha : τ a ≠ a) (l : List (Axis m)) :
    wt τ a l = if ∃ i ∈ l, hit τ a i then triple τ l else 0 := by
  simp only [wt,Pi.add_apply,pull,part,triple_inv τ ht,←mul_add,mark_total τ a ht ha]
  split <;> simp

theorem wt_alt (ht : τ^3 = 1) (ha : τ a ≠ a) : Alt (wt τ a) := by
  classical
  intro u v i j
  have e : (∃ k ∈ u ++ i::j::v, hit τ a k) ↔ (∃ k ∈ u ++ j::i::v, hit τ a k) := by
    simp only [List.mem_append,List.mem_cons]
    exact exists_congr fun k => by tauto
  rw [wt_val τ a ht ha,wt_val τ a ht ha,if_congr e rfl rfl,triple_alt τ u v i j]
  split <;> simp

theorem wt_full (ht : τ^3 = 1) (ha : τ a ≠ a) : wt τ a (axes m (m+2)) ≠ 0 := by
  classical
  obtain ⟨hn,h⟩ := axes_all (m:=m) _ le_rfl
  rw [wt_val τ a ht ha,ite_eq_left ⟨a,(h a).mpr a.isLt,Or.inl rfl⟩,triple]
  exact mul_ne_zero (mul_ne_zero (orient_ne _ hn) (orient_ne _ (hn.map τ.injective)))
    (orient_ne _ ((hn.map τ.injective).map τ.injective))

theorem no_cycle (ht : τ^3 = 1) (hne : τ ≠ 1)
    (H : ℝ × Point m → Point m) (hc : Continuous H)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, x ≠ 0 → H (t,x) ≠ 0)
    (hid : ∀ x, H (0,x) = x) (hs : ∀ x, H (1,x ∘ τ) = H (1,x)) : False := by
  obtain ⟨n,he⟩ := invariant H hc hn
  have hex : ∃ a, τ a ≠ a := by
    by_contra! h
    exact hne (Equiv.ext h)
  obtain ⟨i,hi⟩ := hex
  specialize he _ (wt_alt τ i ht hi)
  have e : (fun x => H (0,x)) = id := funext hid
  rw [e,degree_id] at he
  apply wt_full τ i ht hi
  have hz (x : K) : x+x+x = 0 := by
    have tr : (3:K) = 0 := by decide
    linear_combination x * tr
  rw [he,wt,map_add,map_add,degree_perm τ _ hs,degree_perm τ _ hs,degree_perm τ _ hs,hz]

end
end MF31.Cube.Ternary
