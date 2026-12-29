module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Equality for two ordinary sumsets on an interval. -/
@[expose] public section
namespace RA17.Bands
open Finset
namespace AP
variable {m n t : ℕ}

lemma rise {f : Fin m → ℕ} (hf : StrictMono f) {i j : Fin m} (h : i ≤ j) :
    f i + j.val ≤ f j + i.val := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero =>
    have he : i = ⟨0,hj⟩ := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases e : i.val = j+1
    · have he : i = ⟨_,hj⟩ := Fin.ext e
      subst i
      exact le_rfl
    have hl : i.val ≤ j := by simp only [Fin.le_def] at h; omega
    have h' := ih (by omega) hl
    have h'' := hf (show (⟨j,by omega⟩ : Fin m) < ⟨j+1,hj⟩ from Nat.lt_succ_self _)
    dsimp only at h' ⊢
    omega

lemma index (f : Fin m → Fin n → Fin t)
    (hf : ∀ j, StrictMono fun i => f i j) (hg : ∀ i, StrictMono (f i))
    (ht : m+n = t+1) (i : Fin m) (j : Fin n) : (f i j).val = i.val + j.val := by
  have mono1 (b : Fin n) : StrictMono (fun a => (f a b).val) := fun _ _ h => hf b h
  have mono2 (a : Fin m) : StrictMono (fun b => (f a b).val) := fun _ _ h => hg a h
  have hi := i.isLt
  have hj := j.isLt
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨m-1,by omega⟩
  let j₀ : Fin n := ⟨0,by omega⟩
  let j₁ : Fin n := ⟨n-1,by omega⟩
  have h0 := rise (mono1 j₀) (show i₀ ≤ i by exact Nat.zero_le _)
  have h1 := rise (mono2 i) (show j₀ ≤ j by exact Nat.zero_le _)
  have h2 := rise (mono1 j) (show i ≤ i₁ by exact Nat.le_sub_one_of_lt i.isLt)
  have h3 := rise (mono2 i₁) (show j ≤ j₁ by exact Nat.le_sub_one_of_lt j.isLt)
  dsimp only [i₀,i₁,j₀,j₁] at *
  omega

lemma progression (f : Fin m → ℕ) (g : Fin n → ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hf : StrictMono f)
    (he : ∀ (i : Fin m) (j : Fin n) (k : Fin m) (l : Fin n),
      i.val + j.val = k.val + l.val → f i + g j = f k + g l) :
    ∃ a u : ℕ, 0 < u ∧ ∀ i j, f i + g j = a + (i.val+j.val)*u := by
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨1,by omega⟩
  let j₀ : Fin n := ⟨0,by omega⟩
  let j₁ : Fin n := ⟨1,by omega⟩
  let u := f i₁ - f i₀
  have hf' := hf (show i₀ < i₁ by exact Nat.zero_lt_one)
  have h1 : f i₀ + g j₁ = f i₁ + g j₀ := he _ _ _ _ rfl
  have hf0 : f i₀ + u = f i₁ := Nat.add_sub_of_le hf'.le
  have fval (i : Fin m) : f i = f i₀ + i.val*u := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => simp [i₀]
    | succ i ih =>
      have hx := he ⟨i,by omega⟩ j₁ ⟨i+1,hi⟩ j₀ (by simp [j₁,j₀])
      specialize ih (by omega)
      simp only [Nat.succ_mul] at ih ⊢
      omega
  have gval (j : Fin n) : g j = g j₀ + j.val*u := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => simp [j₀]
    | succ j ih =>
      have hx := he i₁ ⟨j,by omega⟩ i₀ ⟨j+1,hj⟩ (by simp [i₁,i₀,Nat.add_comm])
      specialize ih (by omega)
      simp only [Nat.succ_mul] at ih ⊢
      omega
  exact ⟨f i₀ + g j₀,u, Nat.sub_pos_of_lt hf',fun i j => by rw [fval i,gval j]; ring⟩
end AP

theorem ap {d p : ℕ} (hd : d < 2*p) (hp : ∃ k : ℕ, p = 2^k)
    (I J : Finset (Fin (d+1))) (T : Finset ℕ) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hT : ∀ i ∈ I, ∀ j ∈ J, i.val+j.val ∈ T)
    (h1 : d+p ∈ T) (h2 : d-p ∈ T) (hp' : p ≤ d)
    (he : I.card + J.card = T.card + 1) : d ∈ T := by
  let f (i : Fin I.card) := (I.orderEmbOfFin rfl i).val
  let g (j : Fin J.card) := (J.orderEmbOfFin rfl j).val
  have hf : StrictMono f := fun _ _ h => (I.orderEmbOfFin rfl).strictMono h
  have hg : StrictMono g := fun _ _ h => (J.orderEmbOfFin rfl).strictMono h
  have hi (i) : f i ≤ d := Nat.le_of_lt_succ (I.orderEmbOfFin rfl i).isLt
  have hj (j) : g j ≤ d := Nat.le_of_lt_succ (J.orderEmbOfFin rfl j).isLt
  have hsum (i j) : f i + g j ∈ T :=
    hT _ (I.orderEmbOfFin_mem rfl i) _ (J.orderEmbOfFin_mem rfl j)
  let u := T.orderIsoOfFin rfl
  let k (i j) := u.symm ⟨_,hsum i j⟩
  have hk (i j) : (k i j).val = i.val + j.val :=
    AP.index k (fun _ _ _ h => u.symm.strictMono (Nat.add_lt_add_right (hf h) _))
      (fun _ _ _ h => u.symm.strictMono (Nat.add_lt_add_left (hg h) _)) he i j
  have val (i j) : (u (k i j)).val = f i + g j := by simp [k]
  have hIc := card_pos.mpr hI
  have hJc := card_pos.mpr hJ
  have onto (z) (hz : z ∈ T) : ∃ i j, f i + g j = z := by
    let l := u.symm ⟨z,hz⟩
    have hl := l.isLt
    let i : Fin I.card := ⟨min l.val (I.card-1),by omega⟩
    let j : Fin J.card := ⟨l.val-i.val, by dsimp [i]; omega⟩
    have heq : k i j = l := Fin.ext (by rw [hk]; dsimp [j,i]; omega)
    exact ⟨i,j,by rw [← val,heq]; simp [l]⟩
  obtain ⟨x,y,hxy⟩ := onto _ h1
  obtain ⟨v,w,hvw⟩ := onto _ h2
  have hm : 2 ≤ I.card := by
    by_contra! h
    have e : x = v := Fin.ext (by omega)
    rw [e] at hxy
    have := hj y
    omega
  have hn : 2 ≤ J.card := by
    by_contra! h
    have e : y = w := Fin.ext (by omega)
    rw [e] at hxy
    have := hi x
    omega
  obtain ⟨b,r,hr,prog⟩ := AP.progression f g hm hn hf (by
    intro i j l m ha
    have e : k i j = k l m := Fin.ext (by rw [hk,hk,ha])
    rw [← val,← val,e])
  rw [prog] at hxy hvw
  have hrp : r ∣ 2*p := by
    rw [show 2*p = (x.val+y.val)*r - (v.val+w.val)*r by omega]
    exact Nat.dvd_sub (dvd_mul_left ..) (dvd_mul_left ..)
  have hrd : r ≤ d := by
    let i : Fin I.card := ⟨0,by omega⟩
    let j : Fin J.card := ⟨0,by omega⟩
    let i' : Fin I.card := ⟨1,by omega⟩
    have ha := prog i j
    have hb := prog i' j
    simp only [i,i',j,add_zero,zero_mul,one_mul] at ha hb
    have hi' := hi i'
    unfold i' at hi'
    omega
  have hdvd : r ∣ p := by
    obtain ⟨t,rfl⟩ := hp
    rw [mul_comm,← pow_succ] at hrp
    obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hrp
    apply Nat.pow_dvd_pow
    by_contra! hh
    rw [show l = t+1 by omega,pow_succ] at hrd
    omega
  obtain ⟨s,hs⟩ := hdvd
  rw [mul_comm] at hs
  let a := v.val+w.val+s
  have hle : a ≤ x.val+y.val := by
    apply le_of_mul_le_mul_right _ hr
    dsimp [a]
    rw [add_mul]
    omega
  let i : Fin I.card := ⟨min a (I.card-1),by omega⟩
  let j : Fin J.card := ⟨a-i.val,by dsimp [i]; omega⟩
  have heq : f i + g j = d := by
    rw [prog,show i.val+j.val = a by dsimp [j,i]; omega]
    dsimp [a]
    rw [add_mul]
    omega
  exact heq ▸ hsum i j

#print axioms ap
end RA17.Bands
