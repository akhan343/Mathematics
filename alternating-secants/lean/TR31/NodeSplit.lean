module
public import TR31.NodeNumeric
public import TR31.NodeNormal
public import TR31.NodeRules

/-! # Soundness of internal nodes of the mixed exterior orbit tree -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit
open Binary (masks)
variable {p n t s b f x y i j l : ℕ}

lemma flatten_double {α : Type} (v : α) (k : ℕ) :
    (List.replicate k [v,v]).flatten = List.replicate (2*k) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.mul_succ]
    rfl

lemma flatten_empty {α : Type} (k : ℕ) : (List.replicate k ([] : List α)).flatten = [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

lemma pairs_X (hn : p+1<n) (hx : x = 0 ∨ 2 ≤ p) :
    Splits (List.replicate (2*x) (S (p+1) (n+1)))
      (List.replicate x (F (p+1) n)) (List.replicate x (X p n)) := by
  rcases hx with rfl|hx
  · exact Splits.nil
  · obtain ⟨k,rfl⟩ : ∃ k, p=k+2 := ⟨p-2,by omega⟩
    simpa only [flatten_double,List.flatten_replicate_singleton] using
      (star_two (k:=k) (n:=n) (by omega)).replicate x

lemma pairs_Y (hy : y = 0 ∨ p+3 ≤ n) :
    Splits (List.replicate (2*y) (B (p+1) (n+1)))
      (List.replicate y (Y (p+1) n)) (List.replicate y (F p n)) := by
  rcases hy with rfl|hy
  · exact Splits.nil
  · simpa only [flatten_double,List.flatten_replicate_singleton] using
      (face_two hy).replicate y

lemma rest_addRun (p n : ℕ) (e : Runs) (g : List ℕ) (k : ℕ) :
    rest p n (addRun e g k) = rest p n e ++ List.replicate k (masks p n g) := by
  unfold addRun
  split <;> simp_all [rest,expand]

def assembled (p n t s b f : ℕ) (e : Runs) := blocks t s b f (T p n) (S p n) (B p n) (F p n) e

def child (p n t s b f : ℕ) (r : Layer) (g : List ℕ) (k : ℕ) :=
  assembled p n t (s+r.s) (b+r.b) (f+r.f) (addRun r.other g k)

lemma child_perm (p n t s b f : ℕ) (r : Layer) (g : List ℕ) (k : ℕ) :
    (child p n t s b f r g k).Perm
    (List.replicate t (T p n) ++ List.replicate s (S p n) ++ List.replicate b (B p n) ++
      List.replicate f (F p n) ++ List.replicate k (masks p n g) ++ r.toSpaces p n) := by
  classical
  rw [List.perm_iff_count]
  intro a
  simp only [child,assembled,blocks,rest_addRun,Layer.toSpaces,T,S,B,F,
    List.replicate_add,List.count_append]
  omega

set_option maxHeartbeats 800000 in
lemma assemble (hp : 0<p) (hn : p+1<n) (hx : x=0 ∨ 2 ≤ p) (hy : y=0 ∨ p+3 ≤ n)
    (t s b i j l : ℕ) (rs : Runs) (r r' : Layer)
    (hr : Splits (rest (p+1) (n+1) rs) (r.toSpaces (p+1) n) (r'.toSpaces p n)) :
    Splits (assembled (p+1) (n+1) (t+i) (s+j+2*x) (b+l+2*y) 0 rs)
      (child (p+1) n t (s+i) b (l+x) r (copair (p+1) n) y)
      (child p n i j (l+t) (s+y) r' (pair p n) x) := by
  classical
  have ht := ((tangent_left hp hn).replicate t).append ((tangent_right hp hn).replicate i)
  have hs := (((star_left hn).replicate s).append ((star_right hp hn).replicate j)).append
    (pairs_X hn hx)
  have hb := (((face_left hn).replicate b).append ((face_right hp hn).replicate l)).append
    (pairs_Y hy)
  have h := ((ht.append hs).append hb).append hr
  simp only [List.flatten_replicate_singleton,flatten_empty,List.append_nil] at h
  apply h.transport
  · apply Preserves.perm
    simp only [assembled,blocks,List.replicate_zero,List.append_nil,List.replicate_add]
    exact .refl _
  · apply Preserves.perm
    apply (child_perm _ _ _ _ _ _ _ _ _).trans
    rw [List.perm_iff_count]
    intro a
    simp only [List.replicate_add,List.count_append,Y]
    omega
  · apply Preserves.perm
    apply (child_perm _ _ _ _ _ _ _ _ _).trans
    rw [List.perm_iff_count]
    intro a
    simp only [List.replicate_add,List.count_append,List.count_nil,X]
    omega

lemma split_main {rs : Runs} {c : Step} (hp : 0<p) (hn : p+1<n)
    (hi : c.i ≤ t) (hj : c.j ≤ s) (hl : c.l ≤ b)
    (hx : 2*c.x ≤ c.j) (hy : 2*c.y ≤ b-c.l)
    (hxp : c.x=0 ∨ 2 ≤ p) (hyp : c.y=0 ∨ p+3 ≤ n)
    (he : c.axes.length = rs.length) (ha : ∀ j ∈ c.axes, j < n+1)
    (hv : RunValid (p+1) (n+1) rs) :
    Splits (Node.mk (p+1) (n+1) t s b f rs).without.spaces
      ((Node.mk (p+1) (n+1) t s b f rs).left c).spaces
      ((Node.mk (p+1) (n+1) t s b f rs).right c).spaces := by
  obtain ⟨hs,hvL,hvR⟩ := split_runs p n c.axes rs he ha hv
  have hr := hs.transport (Preserves.refl _)
    (canonical_preserves (by omega) hn _ hvL)
    (canonical_preserves hp (by omega) _ hvR)
  have h := assemble hp hn hxp hyp (t-c.i) (s-c.j) (b-c.l-2*c.y)
    c.i (c.j-2*c.x) c.l rs _ _ hr
  conv at h =>
    arg 1
    rw [show t-c.i+c.i=t by omega,show s-c.j+(c.j-2*c.x)+2*c.x=s by omega,
      show b-c.l-2*c.y+c.l+2*c.y=b by omega]
  simp only [without,left,right,Nat.add_sub_cancel,spaces_eq]
  exact h

theorem split {u : Node} {c : Step} (h : u.Valid) (hc : u.splitCheck c = true)
    (hl : (u.left c).Independent) (hr : (u.right c).Independent) : u.Independent := by
  simp only [splitCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Layered.fast_eq] at hc
  obtain ⟨⟨hp,hn,hi,hj,hb,hx,hy,hxp,hyp,he,hw,hq⟩,ha⟩ := hc
  apply Independent.restore _ h.2.1.le hw
  have ht : u.without.weight = (u.left c).weight+(u.right c).weight := by
    have := weight_without u
    omega
  rw [Independent,lower_iff,ht]
  rw [Independent,lower_iff] at hl hr
  obtain ⟨a,n,t,s,b,f,rs⟩ := u
  cases a with
  | zero => contradiction
  | succ p =>
    cases n with
    | zero => contradiction
    | succ n =>
      dsimp only at hp hn hxp hyp
      exact (split_main (p:=p) (n:=n) (f:=f) (c:=c) (by omega) (by omega)
        hi hj hb hx hy (by omega) (by omega) he ha h.2.2).good hl hr

#print axioms split
end TR31.Node
