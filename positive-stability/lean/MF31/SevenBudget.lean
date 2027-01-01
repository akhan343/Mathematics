module
public import MF31.SevenCharge

/-! # Counting the exceptional pairs and their remaining cost -/
@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
open scoped Classical
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ
namespace Charge
variable {A : M} {d r g : ℝ} {s t j : V}

def nbr (A : M) (i : V) := univ.filter (fun k => bad A i k)
def count (A : M) := ∑ i, (nbr A i).card
def total (A : M) (d : ℝ) := ∑ i, ∑ k, extra A d i k

theorem row_eq (A : M) (i : V) : ∑ k, val A i k = ((nbr A i).card : ℝ) := by
  simp only [val,nbr,← sum_filter, sum_const, nsmul_eq_mul,mul_one]

theorem count_eq (A : M) : ∑ i, ∑ k, val A i k = (count A : ℝ) := by
  simp only [row_eq,count,Nat.cast_sum]

theorem total_eq (A : M) (d : ℝ) : total A d = mass A - count A*d^2 := by
  simp only [total, extra, sum_sub_distrib, ← Finset.sum_mul, count_eq]
  rfl

theorem count_lt (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) : count A < 10 := by
  have hn : 0 ≤ total A d := sum_nonneg fun i _ =>
    sum_nonneg fun k _ => pos h hd ha i k
  rw [total_eq] at hn
  have hl : (count A : ℝ) < 10 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg d)
    linarith
  exact_mod_cast hl

private theorem oriented_bound {w f : V → V → ℝ}
    (hle : ∀ i k, f i k + f k i ≤ w i k) :
    2*(∑ i, ∑ k, f i k) ≤ ∑ i, ∑ k, w i k := by
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ => hle i k
  simp only [sum_add_distrib] at ht
  rw [sum_comm (f := fun i k => f k i)] at ht
  linarith

theorem at_most_one (h : (nbr A i).card = 1) {j k : V}
    (hj : bad A i j) (hk : bad A i k) : j = k :=
  card_le_one.mp h.le j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    k (mem_filter.mpr ⟨mem_univ _,hk⟩)

private theorem find_clean {A : M}
    (hl : count A < 10) : ∃ j, Clean A j := by
  by_cases h0 : ∃ j, ∀ i, ¬bad A i j
  · obtain ⟨j,hj⟩ := h0
    exact ⟨j,fun i h => (hj i h).elim,fun i k h => (hj i h).elim⟩
  push Not at h0
  have hd (i : V) : 1 ≤ (nbr A i).card := by
    obtain ⟨j,hj⟩ := h0 i
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(bad_comm A j i).mp hj⟩⟩
  let S := univ.filter (fun i => (nbr A i).card = 1)
  have hs : 5 ≤ S.card := by
    have h1 : ∑ _i ∈ S, 1 ≤ ∑ i ∈ S, (nbr A i).card :=
      sum_le_sum fun i _ => hd i
    have h2 : ∑ _i ∈ Sᶜ, 2 ≤ ∑ i ∈ Sᶜ, (nbr A i).card := by
      apply sum_le_sum
      intro i hi
      have hne : (nbr A i).card ≠ 1 := by simpa [S] using hi
      have := hd i
      omega
    have h3 := add_le_add h1 h2
    rw [sum_add_sum_compl,sum_const,sum_const,card_compl,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul] at h3
    unfold count at hl
    omega
  obtain ⟨i,j,hi,hj,hij⟩ : ∃ i j, i ∈ S ∧ j ∈ S ∧ bad A i j := by
    by_contra! hn
    let f (i j : V) := if i ∈ S then val A i j else 0
    have he : ∑ i, ∑ j, f i j = (S.card : ℝ) := by
      simp only [f,← ite_sum_zero, row_eq, ← sum_filter,filter_mem_eq_inter,univ_inter]
      rw [sum_congr (g := fun _ => (1:ℝ)) rfl
        (fun i hi => by rw [(mem_filter.mp hi).2];simp),sum_const,nsmul_eq_mul,mul_one]
    have ht : 2*(∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, val A i j := by
      apply oriented_bound
      intro i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp [f,hi,hj,val,hn i j hi hj,(bad_comm A i j).not.mp (hn i j hi hj)]
        · simp [f,hi,hj]
      by_cases hj : j ∈ S
      · simp [f,hi,hj,sym_val A j i]
      simp [f,hi,hj,val]; split <;> norm_num
    rw [he,count_eq] at ht
    have : 2*S.card ≤ count A := by exact_mod_cast ht
    omega
  have hdi := (mem_filter.mp hi).2
  have hdj := (mem_filter.mp hj).2
  have hji := (bad_comm A i j).mp hij
  have hc {a b : V} (hab : bad A a b) (ha : (nbr A a).card = 1)
      (hb : (nbr A b).card = 1) (hp : 0 ≤ A a b) : Clean A b := by
    refine ⟨?_,fun p q h₁ h₂ => at_most_one hb ((bad_comm _ _ _).mp h₁) ((bad_comm _ _ _).mp h₂)⟩
    intro p hp'
    have : p = a := at_most_one hb ((bad_comm _ _ _).mp hp') ((bad_comm _ _ _).mp hab)
    subst p
    exact ⟨hp,fun k hk => at_most_one ha hk hab⟩
  rcases le_or_gt 0 (A i j) with hh|hh
  · exact ⟨j,hc hij hdi hdj hh⟩
  exact ⟨i,hc hji hdj hdi (nonneg_of_mul_nonpos_right hij hh)⟩

private def demand (A : M) (s t j i k : V) :=
  (i = s ∧ bad A s k) ∨ (i = j ∧ (k = s ∨ k = t))
private def pay (A : M) (d : ℝ) (s t j i k : V) :=
  if demand A s t j i k then extra A d i k else 0

private theorem pay_sum (h : s ≠ j) (h' : s ≠ t) :
    (∑ i, ∑ k, pay A d s t j i k) = budget A d s + extra A d s j + extra A d t j := by
  have hd (i k : V) : pay A d s t j i k =
      (if i=s then (if bad A s k then extra A d s k else 0) else 0) +
      (if i=j then ((if k=s then extra A d j s else 0) + (if k=t then extra A d j t else 0))
        else 0) := by
    unfold pay demand
    split_ifs <;> grind
  simp only [hd,sum_add_distrib,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  rw [sym_extra A d j s,sym_extra A d j t,← add_assoc]
  rfl

private theorem disjoint_self (hd : 0 < d) (ha : ∀ i, d < A i i) (h : s ≠ j) (h' : t ≠ j)
    (hn : ¬bad A s j) (i k : V) : demand A s t j i k → ¬demand A s t j k i := by
  have hh : ¬bad A s s := fun e => ne hd ha e rfl
  unfold demand
  grind

theorem few (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) (hg : ∀ i k, ¬bad A i k → 0 < A i k)
    (hr : 0 < r) (he : A*A = d • A + r • A⁻¹ + g • 1) : count A < 8 := by
  obtain ⟨j,hj⟩ := find_clean (count_lt h hd ha hm)
  obtain ⟨s,t,hs,_,hb,hn,_,hx⟩ := force h hd ha hm hg hr he hj
  have hbound : 2*(∑ i, ∑ k, pay A d s t j i k) ≤ total A d := by
    apply oriented_bound
    intro i k
    have hn' := disjoint_self (s := s) (t := t) hd ha hs (by rintro rfl; contradiction) hn i k
    unfold pay
    rw [sym_extra A d k i]
    have := pos h hd ha i k
    split_ifs <;> grind
  rw [pay_sum hs (ne hd ha hb),total_eq] at hbound
  by_contra! hlarge
  have hc : (8:ℝ) ≤ count A := by exact_mod_cast hlarge
  linarith only [hm,hx,hbound,mul_le_mul_of_nonneg_right hc (sq_nonneg d)]

private def pin (a b i k : V) : ℝ :=
  if ({i,k} : Finset V) = {a,b} then 1 else 0

private theorem pair_cases {i j a b : V} (hne : a ≠ b)
    (he : ({i,j} : Finset V) = {a,b}) : (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  have h1 : a ∈ ({i,j} : Finset V) := by rw [he]; simp
  have h2 : b ∈ ({i,j} : Finset V) := by rw [he]; simp
  simp at h1 h2
  grind

private theorem pin_eq {a b : V} (hn : a ≠ b) : (∑ i, ∑ k, pin a b i k) = 2 := by
  have he (i k : V) : pin a b i k =
      (if i=a then (if k=b then (1:ℝ) else 0) else 0) +
      (if i=b then (if k=a then (1:ℝ) else 0) else 0) := by
    unfold pin
    have h1 := @pair_cases i k a b hn
    have h2 : ({b,a} : Finset V) = {a,b} := pair_comm _ _
    split_ifs <;> grind
  simp only [he,sum_add_distrib,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  norm_num

private theorem edge_val (hd : 0 < d) (ha : ∀ i, d < A i i) {a b i k : V}
    (hb : bad A a b) (he : ({i,k} : Finset V) = {a,b}) : val A i k = 1 := by
  unfold val
  rw [ite_eq_left]
  rcases pair_cases (ne hd ha hb) he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hb
  exact (bad_comm _ _ _).mp hb

theorem no_four (hd : 0 < d) (ha : ∀ i, d < A i i) (hc : count A < 8)
    (a b c e f g p q : V) (hn : ([{a,b},{c,e},{f,g},{p,q}] : List (Finset V)).Nodup)
    (h1 : bad A a b) (h2 : bad A c e) (h3 : bad A f g) (h4 : bad A p q) : False := by
  have hle (i k : V) : pin a b i k + pin c e i k + pin f g i k + pin p q i k ≤ val A i k := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      or_false,not_or,List.nodup_nil,and_true] at hn
    have hn0 : 0 ≤ val A i k := ite_nonneg zero_le_one le_rfl
    have hi := @edge_val A d hd ha a b i k h1
    have hj := @edge_val A d hd ha c e i k h2
    have hl := @edge_val A d hd ha f g i k h3
    have hm := @edge_val A d hd ha p q i k h4
    unfold pin
    split_ifs <;> grind
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ => hle i k
  simp only [sum_add_distrib,pin_eq (ne hd ha h1),pin_eq (ne hd ha h2),
    pin_eq (ne hd ha h3),pin_eq (ne hd ha h4),count_eq] at hsum
  have hh : (count A:ℝ) < 8 := by exact_mod_cast hc
  linarith

private theorem is_matching (hd : 0 < d) (ha : ∀ i, d < A i i) (hc : count A < 8)
    (a b c e f g : V) (hn : [a,b,c,e,f,g].Nodup)
    (h1 : bad A a b) (h2 : bad A c e) (h3 : bad A f g) :
    (∀ i x y, bad A i x → bad A i y → x = y) ∧ (∃ j, ∀ i, ¬bad A i j) ∧
    6 ≤ count A := by
  let S := [a,b,c,e,f,g].toFinset
  have hs : S.card = 6 := List.toFinset_card_of_nodup hn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,not_or,List.nodup_nil,and_true] at hn
  have h12 : ({a,b} : Finset V) ≠ {c,e} := by
    intro he
    have := pair_cases (ne hd ha h2) he
    grind
  have h13 : ({a,b} : Finset V) ≠ {f,g} := by
    intro he
    have := pair_cases (ne hd ha h3) he
    grind
  have h23 : ({c,e} : Finset V) ≠ {f,g} := by
    intro he
    have := pair_cases (ne hd ha h3) he
    grind
  have all (i j : V) (hb : bad A i j) :
      (i=a ∧ j=b) ∨ (i=b ∧ j=a) ∨ (i=c ∧ j=e) ∨ (i=e ∧ j=c) ∨
        (i=f ∧ j=g) ∨ (i=g ∧ j=f) := by
    have hh : ({i,j} : Finset V) = {a,b} ∨ ({i,j} : Finset V) = {c,e} ∨
        ({i,j} : Finset V) = {f,g} := by
      by_contra! hh
      apply no_four hd ha hc i j a b c e f g _ hb h1 h2 h3
      simp [hh,h12,h13,h23]
    rcases hh with h|h|h
    · have := pair_cases (ne hd ha h1) h
      grind
    · have := pair_cases (ne hd ha h2) h
      grind
    · have := pair_cases (ne hd ha h3) h
      grind
  refine ⟨?_,?_,?_⟩
  · intro i x y hx hy
    have hi := all i x hx
    have hj := all i y hy
    grind
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Sᶜ.card by rw [card_compl,hs,Fintype.card_fin]; decide)
    simp [S] at hj
    refine ⟨j,fun i hi => ?_⟩
    have := all i j hi
    grind
  · have he (i j : V) (hij : bad A i j) : 1 ≤ (nbr A i).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩⟩
    have hsum : ∑ _i ∈ S, 1 ≤ ∑ i ∈ S, (nbr A i).card := by
      apply sum_le_sum
      intro i hi
      simp [S] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · exact he _ _ h1
      · exact he _ _ ((bad_comm _ _ _).mp h1)
      · exact he _ _ h2
      · exact he _ _ ((bad_comm _ _ _).mp h2)
      · exact he _ _ h3
      · exact he _ _ ((bad_comm _ _ _).mp h3)
    rw [sum_const,hs,smul_eq_mul,mul_one] at hsum
    exact hsum.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega))

private theorem pay_both (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    {p q : V} (match' : ∀ i x y, bad A i x → bad A i y → x = y)
    (iso : ∀ i, ¬bad A i j)
    (hst : bad A s t) (hpq : bad A p q) (hsj : s ≠ j)
    (hps : ¬bad A p s) (hqs : ¬bad A q s) (hps' : p ≠ s)
    (i k : V) :
    pay A d s t j i k + pay A d p q s i k +
      (pay A d s t j k i + pay A d p q s k i) ≤ extra A d i k := by
  have h₁ : p ≠ j := fun e => iso q (e ▸ (bad_comm A _ _).mp hpq)
  have h₂ : q ≠ j := fun e => iso p (e ▸ hpq)
  have h₃ : t ≠ j := fun e => iso s (e ▸ hst)
  have h₄ : t ≠ p := by
    rintro rfl
    exact hps ((bad_comm A _ _).mp hst)
  have h₅ : t ≠ q := by
    rintro rfl
    exact hqs ((bad_comm A _ _).mp hst)
  have h₆ : q ≠ s := by rintro rfl; contradiction
  have h₇ := ne hd ha hst
  have h₈ := ne hd ha hpq
  have hp1 (x : V) : bad A s x → x = t := fun hh => match' s x t hh hst
  have hp2 (x : V) : bad A p x → x = q := fun hh => match' p x q hh hpq
  have := pos h hd ha i k
  unfold pay demand
  rw [sym_extra A d k i]
  split_ifs <;> grind

theorem no_three (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) (hg : ∀ i k, ¬bad A i k → 0 < A i k)
    (hr : 0 < r) (he : A*A = d • A + r • A⁻¹ + g • 1) (hc : count A < 8)
    (a b c e f l : V) (hn : [a,b,c,e,f,l].Nodup)
    (h1 : bad A a b) (h2 : bad A c e) (h3 : bad A f l) : False := by
  obtain ⟨match',⟨j,iso⟩,hcount⟩ := is_matching hd ha hc a b c e f l hn h1 h2 h3
  have hj : Clean A j := ⟨fun i hi => (iso i hi).elim,fun i k hi => (iso i hi).elim⟩
  obtain ⟨s,t,hs,hu,hst,_,_,hx⟩ := force h hd ha hm hg hr he hj
  have hs' : Clean A s := by
    refine ⟨?_,fun i k hi hk =>
      match' s i k ((bad_comm _ _ _).mp hi) ((bad_comm _ _ _).mp hk)⟩
    intro i hi
    have hi' := match' s i t ((bad_comm _ _ _).mp hi) hst
    subst i
    exact ⟨nonneg_of_mul_nonpos_right hst hu,fun k hk => match' t k s hk hi⟩
  obtain ⟨p,q,hp,_,hpq,hps,hqs,hy⟩ := force h hd ha hm hg hr he hs'
  have hbound : 2*(∑ i, ∑ k, (pay A d s t j i k + pay A d p q s i k)) ≤ total A d :=
    oriented_bound (pay_both h hd ha match' iso hst hpq hs hps hqs hp)
  simp only [sum_add_distrib,pay_sum hs (ne hd ha hst),pay_sum hp (ne hd ha hpq),
    total_eq] at hbound
  have hc' : (6:ℝ) ≤ count A := by exact_mod_cast hcount
  linarith only [hbound,hm,hx,hy,mul_le_mul_of_nonneg_right hc' (sq_nonneg d)]

end Charge
end
end MF31.SevenGraph
