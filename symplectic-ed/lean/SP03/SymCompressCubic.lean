module
public import SP03.SymCompressSector

/-! Odd cubic reductions give module generation over the invariant variables.
If the first triple has even parity, the tail must contain an odd letter.
Pairing that letter with two of the first three of equal parity gives the
required odd triple. No uniform assumption about even cubics is used. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Pencil
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place Window

set_option maxHeartbeats 2000000
variable {K A I σ : Type} [Field K] [CommRing A] [Algebra K A]
variable {g : I → A} {U V : Submodule K A} (q : MvPolynomial σ K →ₐ[K] A)

def letter (i : σ) := q (X i)
def prod (l : List σ) := (l.map (letter q)).prod

theorem prod_cons (i : σ) (l : List σ) : prod q (i::l) = letter q i * prod q l := rfl

theorem prod_append (l r : List σ) : prod q (l++r) = prod q l * prod q r := by
  rw [prod,prod,prod,List.map_append,List.prod_append]

theorem prod_times {d : ℕ} (l : List σ) {y : A} (hy : y ∈ F q d) :
    prod q l * y ∈ F q (d+l.length) := by
  induction l with
  | nil => rw [show prod q [] = 1 from rfl,one_mul]; exact hy
  | cons i l ih =>
    rw [prod_cons,mul_assoc,List.length_cons,← Nat.add_assoc]
    exact F_times q ih i

theorem prod_in (l : List σ) : prod q l ∈ F q l.length := by
  have h := prod_times q l (show (1:A) ∈ F q 0 from ⟨1,one_word _,map_one q⟩)
  rwa [mul_one,zero_add] at h

theorem list_span (V : Submodule K A) (d : ℕ)
    (h : ∀ l : List σ, l.length ≤ d → prod q l ∈ V) : F q d ≤ V := by
  induction d generalizing V with
  | zero =>
    rw [F,Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = 1)
    change q 1 ∈ V
    rw [map_one]; exact h [] le_rfl
  | succ n ih =>
    have k := ih V (fun l hl => h l (Nat.le_succ_of_le hl))
    rw [F,Submodule.map_le_iff_le_comap] at k ⊢
    apply grow_le k
    intro i p hp
    have a : F q n ≤ V.comap (LinearMap.mulLeft K (letter q i)) :=
      ih _ fun l hl => h (i::l) (Nat.succ_le_succ hl)
    change q (X i*p) ∈ V
    rw [map_mul]
    exact a ⟨p,hp,rfl⟩

def odd3 (b : σ → Bool) (i j k : σ) := (b i ^^ b j ^^ b k) = true

theorem step_times {y : A} (hy : y ∈ U) (i : I) : g i * y ∈ step g U :=
  Submodule.mem_sup_right (le_iSup (fun j : I => U.map
    (LinearMap.mulLeft K (g j))) i ⟨y,hy,rfl⟩)

def cubics (g : I → A) (b : σ → Bool) : Prop :=
  ∀ i j k, letter q i ∉ Set.range g → letter q j ∉ Set.range g → letter q k ∉ Set.range g →
    odd3 b i j k → letter q i * letter q j * letter q k ∈ step g (F q 2)

theorem all_cubics {b : σ → Bool} (h : cubics q g b) {i j k : σ} (odd : odd3 b i j k) :
    letter q i * letter q j * letter q k ∈ step g (F q 2) := by
  have pair (a b : σ) : letter q a * letter q b ∈ F q 2 := by
    have t := prod_in q [a,b]
    rwa [prod_cons,prod_cons,show prod q [] = 1 from rfl,mul_one] at t
  by_cases hi : letter q i ∈ Set.range g
  · obtain ⟨l,e⟩ := hi
    rw [← e,mul_assoc]
    exact step_times (pair j k) l
  by_cases hj : letter q j ∈ Set.range g
  · obtain ⟨l,e⟩ := hj
    rw [← e,mul_comm _ (g l),mul_assoc]
    exact step_times (pair i k) l
  by_cases hk : letter q k ∈ Set.range g
  · obtain ⟨l,e⟩ := hk
    rw [← e,mul_comm]
    exact step_times (pair i j) l
  exact h _ _ _ hi hj hk odd

theorem extract {b : σ → Bool} (S : A →ₐ[K] A)
    (sign : ∀ i, S (letter q i) = if b i then -letter q i else letter q i)
    (i j k : σ) (l : List σ) :
    S (prod q (i::j::k::l)) = prod q (i::j::k::l) ∨
    ∃ a u v r, odd3 b a u v ∧ r.length = l.length ∧
      prod q (i::j::k::l) = prod q r * (letter q a * letter q u * letter q v) := by
  by_cases e : odd3 b i j k
  · right; exact ⟨i,j,k,l,e,rfl,by simp only [prod_cons]; ac_rfl⟩
  by_cases h : ∀ m ∈ l, b m = false
  · have fixed : S (prod q l) = prod q l := by
      clear e
      induction l with
      | nil => exact map_one S
      | cons a r ih =>
        rw [prod_cons,map_mul,sign,h a (by simp),ih (by intro m hm; exact h m (by simp [hm]))]
        rfl
    left
    unfold odd3 at e
    simp only [prod_cons,map_mul,fixed,sign]
    cases hi : b i <;> cases hj : b j <;> cases hk : b k <;> simp_all
  right
  push Not at h
  obtain ⟨m,hm,t⟩ := h
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
  have pair : odd3 b i j m ∨ odd3 b i k m ∨ odd3 b j k m := by
    unfold odd3
    cases hi : b i <;> cases hj : b j <;> cases hk : b k <;> simp_all
  rcases pair with p|p|p
  · exact ⟨i,j,m,k::(u++v),p,by simp; omega,by simp only [prod_cons,prod_append]; ac_rfl⟩
  · exact ⟨i,k,m,j::(u++v),p,by simp; omega,by simp only [prod_cons,prod_append]; ac_rfl⟩
  exact ⟨j,k,m,i::(u++v),p,by simp; omega,by simp only [prod_cons,prod_append]; ac_rfl⟩

theorem cubic_generate (sur : Function.Surjective q) (P : A →ₗ[K] A)
    (comm : ∀ i y, P (g i*y) = g i*P y)
    (S : A →ₐ[K] A) (kill : ∀ y, S y = y → P y = 0)
    {b : σ → Bool} (sign : ∀ i, S (letter q i) = if b i then -letter q i else letter q i)
    (h : cubics q g b) :
    LinearMap.range P ≤ hull g (piece q P 2) := by
  let H := hull g (piece q P 2)
  let V := H.comap P
  have closed : stable g V := by
    intro i y hy
    change P (g i * y) ∈ H
    rw [comm]; exact hull_stable _ _ i _ hy
  have gen (n : ℕ) : F q n ≤ V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      apply list_span
      intro l hl
      by_cases short : l.length ≤ 2
      · exact base_le _ _ ⟨_,F_mono q short (prod_in q l),rfl⟩
      rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩
      · simp at short
      · simp at short
      · simp at short
      rcases extract q S sign i j k l with f|⟨a,u,v,r,t,w,e⟩
      · change P _ ∈ H
        rw [kill _ f]
        exact H.zero_mem
      rw [e]
      have l' : F q 2 ≤ V.comap (LinearMap.mulLeft K (prod q r)) := by
        intro y hy
        simp only [List.length_cons] at hl
        exact ih (2+r.length) (by omega) (prod_times q r hy)
      exact step_le l' (pre_stable closed _) (all_cubics q h t)
  rintro _ ⟨y,rfl⟩
  obtain ⟨p,rfl⟩ := sur y
  obtain ⟨n,k⟩ := exhaustive (Submodule.span K {(1 : MvPolynomial σ K)}) p
    (Submodule.subset_span (Set.mem_singleton 1))
  rw [mul_one] at k
  exact gen n ⟨p,k,rfl⟩

#print axioms extract
#print axioms cubic_generate

end SP03.SymmetricCut.Compressed.Pencil
end
