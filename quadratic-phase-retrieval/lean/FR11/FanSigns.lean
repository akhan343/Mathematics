module
public import FR11.FanRelations

/-!
# Integral alternating cochains

At each step split the previous coboundary between a cochain and its
antipode, according to the sign of the maximal absolute label. On chains
free of complementary pairs the split is unambiguous. The cochain of
degree d vanishes when there are at most d absolute labels.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan

def Compatible (s : List ℤ) : Prop := Clique (fun x y => x ≠ -y) s
def Bounded (k : ℕ) (s : List ℤ) : Prop := ∀ x ∈ s, -(k : ℤ) ≤ x ∧ x ≤ k
def Fav (s : List ℤ) : Prop := ∃ k ∈ s, 0 < k ∧ ∀ x ∈ s, -k ≤ x ∧ x ≤ k

theorem Compatible.sub {s t : List ℤ} (hs : Compatible s) (h : t.Sublist s) :
    Compatible t := fun x hx y hy => hs x (h.subset hx) y (h.subset hy)

theorem Compatible.neg {s : List ℤ} (hs : Compatible s) : Compatible (s.map Neg.neg) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  have h := hs x hx y hy
  omega

theorem Compatible.fav {s : List ℤ} (hs : Compatible s) (h : s ≠ []) :
    Fav (s.map Neg.neg) ↔ ¬ Fav s := by
  constructor
  · rintro ⟨i,hi,_,hmax⟩ ⟨j,hj,_,hmax'⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h₁ := (hmax (-j) (List.mem_map_of_mem hj)).1
    have h₂ := (hmax' x hx).1
    exact hs x hx j hj (by omega)
  · intro hf
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image s.toFinset Int.natAbs
      (by simpa using h)
    simp only [List.mem_toFinset] at hx hm
    have hn := hs x hx x hx
    by_cases hp : 0 < x
    · exact (hf ⟨x,hx,hp,fun y hy => by have := hm y hy; omega⟩).elim
    refine ⟨-x,List.mem_map_of_mem hx,by omega,?_⟩
    intro j hj
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    have := hm y hy
    omega

open Classical in
def north : ℕ → Chain ℤ →+ ℤ
  | 0 => extend (fun s => if Fav s then count (atom s) else 0)
  | n+1 => extend (fun s => if Fav s then north n (bd (atom s)) else 0)

open Classical in
theorem north_succ (n : ℕ) (s : List ℤ) :
    north (n+1) (atom s) = if Fav s then north n (bd (atom s)) else 0 := by
  rw [north,extend_atom]

def south (n : ℕ) : Chain ℤ →+ ℤ := (north n).comp (push Neg.neg)
def full (n : ℕ) : Chain ℤ →+ ℤ := north n + parity n • south n

theorem full_apply (n : ℕ) (c : Chain ℤ) :
    full n c = north n c + parity n * south n c := by simp [full]

theorem full_zero {c : Chain ℤ} (hc : Span Compatible c) :
    full 0 c = count c := by
  apply hc.eval
  intro s hs
  by_cases h : s = []
  · simp [h, full, south, north, count]
  by_cases hf : Fav s <;>
    simp [full,south,north,hs.fav h,hf,count]

theorem south_apply (n : ℕ) (c : Chain ℤ) : south n c = north n (push Neg.neg c) := rfl

theorem full_step (n : ℕ) {c : Chain ℤ} (hc : Span Compatible c) :
    full (n+1) c = north n (bd c) := by
  induction n generalizing c with
  | zero =>
    change full _ c = (north 0).comp bd c
    apply hc.eval
    intro s hs
    have hp : Span Compatible (bd (atom s)) :=
      (bd_span s).mono (fun t ht => hs.sub ht.2)
    have e := full_zero hp
    rw [full_apply,parity_zero,one_mul,count_bd,south_apply] at e
    by_cases h : s = []
    · simp [h,full,south,north]
    by_cases hf : Fav s
    · simp only [full_apply,south_apply,push_atom,north,extend_atom,hs.fav h,hf,
        not_true_eq_false,ite_false,ite_true,mul_zero,add_zero,AddMonoidHom.comp_apply]
    · rw [full_apply,south_apply,push_atom,north_succ,north_succ]
      simp only [hs.fav h,hf,not_false_eq_true,ite_false,ite_true,
        AddMonoidHom.comp_apply,parity_succ,parity_zero,← push_atom,bd_push]
      omega
  | succ n ih =>
    change full _ c = (north (n+1)).comp bd c
    apply hc.eval
    intro s hs
    have hp : Span Compatible (bd (atom s)) :=
      (bd_span s).mono (fun t ht => hs.sub ht.2)
    have e := ih hp
    rw [full_apply,bd_bd,map_zero,south_apply] at e
    by_cases h : s = []
    · simp [h,full,south,north]
    by_cases hf : Fav s
    · rw [full_apply,south_apply,push_atom,north_succ,north_succ]
      simp [hs.fav h,hf]
    · rw [full_apply,south_apply,push_atom,north_succ,north_succ]
      simp only [hs.fav h,hf,not_false_eq_true,ite_false,ite_true,
        AddMonoidHom.comp_apply,parity_succ (n+1),← push_atom,bd_push,neg_mul]
      omega

theorem full_bd (n : ℕ) {s : List ℤ} (hs : Compatible s) :
    north n (bd (atom s)) + parity n * south n (bd (atom s)) = 0 := by
  have hp : Span Compatible (bd (atom s)) :=
    (bd_span s).mono fun _ ht => hs.sub ht.2
  rw [← full_apply]
  cases n with
  | zero => rw [full_zero hp,count_bd]
  | succ n => rw [full_step n hp,bd_bd,map_zero]

theorem north_missing (n : ℕ) {s : List ℤ} (hs : Compatible s)
    (hb : Bounded (n+1) s) (ha : (n+1 : ℤ) ∉ s) : north n (atom s) = 0 := by
  induction n generalizing s with
  | zero =>
    have hn : ¬ Fav s := by
      rintro ⟨x,hx,hp,_⟩
      have h := hb x hx
      exact ha (by rwa [show (↑(0 : ℕ)+1 : ℤ) = x by omega])
    simp [north,hn]
  | succ n ih =>
    rw [north,extend_atom]
    split
    · rename_i hf
      obtain ⟨x,hx,_,hm⟩ := hf
      have hb' : Bounded (n+1) s := by
        intro y hy
        have h := hb x hx
        have e : x ≠ (↑(n+1 : ℕ) + 1 : ℤ) := by rintro rfl; contradiction
        have := hm y hy
        omega
      by_cases hp : (n+1 : ℤ) ∈ s
      · have hz : south n (bd (atom s)) = 0 := by
          apply (bd_span s).eval (south n) 0
          intro t ht
          rw [south_apply,push_atom]
          apply ih (hs.sub ht.2).neg
          · intro z hz
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
            have := hb' y (ht.2.subset hy)
            omega
          · intro h
            obtain ⟨y,hy,he⟩ := List.mem_map.mp h
            exact hs _ hp _ (ht.2.subset hy) he.symm
        have e := full_bd n hs
        rwa [hz,mul_zero,add_zero] at e
      · apply (bd_span s).eval (north n) 0
        intro t ht
        exact ih (hs.sub ht.2) (fun y hy => hb' y (ht.2.subset hy))
          (fun h => hp (ht.2.subset h))
    · rfl

theorem north_vanish (n : ℕ) {a : Chain ℤ}
    (ha : Span (fun s => Compatible s ∧ Bounded n s) a) : north n a = 0 := by
  apply ha.eval (north n) 0
  intro s hs
  exact north_missing n hs.1 (fun x hx => by have := hs.2 x hx; omega)
    (fun h => by have := hs.2 _ h; omega)

end FR11.Fan
