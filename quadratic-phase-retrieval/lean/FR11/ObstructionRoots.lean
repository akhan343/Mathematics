module

public import FR11.ObstructionCount

/-!
# Padded factorizations of complex binary sextics

A unit pair (a,b) represents a factor aX+b, including the factor at infinity
when a = 0. We use a compact parameter set of representatives. There is no
choice of a continuous ordering of the roots.
-/

@[expose] public section
noncomputable section

namespace FR11.Sextic

open Finset Polynomial NormedSpace

abbrev Fac := Metric.sphere (0 : ℂ × ℂ) 1

theorem fac_norm (y : Fac) : ‖y.val‖ = 1 := by simp

theorem fac_ne (y : Fac) : y.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [fac_norm]; norm_num)

theorem fac_snd_ne (y : Fac) (h : y.val.1 = 0) : y.val.2 ≠ 0 := by
  intro e
  exact fac_ne y (Prod.ext h e)

theorem fac_rep (a b : ℂ) (h : (a,b) ≠ 0) :
    ∃ y : Fac, ∃ r : ℂ, r ≠ 0 ∧ a = r * y.val.1 ∧ b = r * y.val.2 := by
  let z := (a,b)
  let y : Fac := ⟨NormedSpace.normalize z, by
    simpa [Metric.mem_sphere] using (show z ≠ 0 from h)⟩
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have e : ‖z‖ • y.val = z := norm_smul_normalize z
  refine ⟨y, ‖z‖, by exact_mod_cast hr, ?_, ?_⟩
  · simpa [Complex.real_smul, z] using congrArg Prod.fst e.symm
  · simpa [Complex.real_smul, z] using congrArg Prod.snd e.symm

def lin (y : Fac) : ℂ[X] := C y.val.1 * X + C y.val.2

theorem lin_ne (y : Fac) : lin y ≠ 0 := by
  intro h
  apply fac_ne y
  apply Prod.ext
  · simpa [lin, coeff_C_mul_X] using congrArg (fun p : ℂ[X] => p.coeff 1) h
  · simpa [lin, coeff_C_mul_X] using congrArg (fun p : ℂ[X] => p.coeff 0) h

theorem lin_deg (y : Fac) : (lin y).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)

def facProd (y : Label → Fac) (s : Block) : ℂ[X] := ∏ i ∈ s, lin (y i)

theorem facProd_ne (y : Label → Fac) (s : Block) : facProd y s ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => lin_ne _)

theorem facProd_deg (y : Label → Fac) (s : Block) : (facProd y s).natDegree ≤ s.card := by
  apply (natDegree_prod_le _ _).trans
  simpa using sum_le_sum (s := s) (fun i _ => lin_deg (y i))

theorem facProd_split (y : Label → Fac) (s : Block) :
    facProd y s * facProd y sᶜ = facProd y univ := prod_mul_prod_compl _ _

theorem facProd_update (y : Label → Fac) (s : Block) (i : Label) (hi : i ∉ s) (u : Fac) :
    facProd (Function.update y i u) (insert i s) = lin u * facProd y s := by
  rw [facProd, prod_insert hi, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

private theorem first_factor {p : ℂ[X]} {n : ℕ} (hp : p ≠ 0) (hd : p.natDegree ≤ n + 1) :
    ∃ a b : ℂ, (a,b) ≠ 0 ∧ ∃ q : ℂ[X], p = (C a * X + C b) * q ∧ q.natDegree ≤ n := by
  by_cases hz : p.natDegree = 0
  · exact ⟨0, 1, by simp, p, by simp, by omega⟩
  have hp' : p.degree ≠ 0 := by
    intro h
    apply hz
    exact natDegree_eq_of_degree_eq_some h
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_root p hp'
  obtain ⟨q, he⟩ := dvd_iff_isRoot.mpr hz'
  refine ⟨1, -z, by simp, q, by simpa [sub_eq_add_neg] using he, ?_⟩
  have hq : q ≠ 0 := by rintro rfl; simp [he] at hp
  rw [he, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hd
  omega

theorem factorize (s : Block) (p : ℂ[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ s.card) :
    ∃ y : Label → Fac, ∃ c : ℂ, p = C c * facProd y s := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨y, _⟩ := fac_rep 1 0 (by simp)
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (by simpa using hd)
    exact ⟨fun _ => y, c, by simpa [facProd] using hc.symm⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hd
    obtain ⟨a,b,h,u,hu,hd'⟩ := first_factor hp hd
    have hne : u ≠ 0 := by rintro rfl; simp [hu] at hp
    obtain ⟨y,c,hc⟩ := ih u hne hd'
    obtain ⟨w,r,_,ha,hb⟩ := fac_rep a b h
    refine ⟨Function.update y i w, r * c, ?_⟩
    rw [facProd_update y s i hi, hu, hc, ha, hb, lin]
    simp only [map_mul]
    ring

def key (y : Fac) : Option ℂ := if y.val.1 = 0 then none else some (-(y.val.1⁻¹ * y.val.2))

def monicPart : Option ℂ → ℂ[X]
  | none => 1
  | some z => X - C z

theorem lin_split (y : Fac) : ∃ a : ℂ, a ≠ 0 ∧ lin y = C a * monicPart (key y) := by
  by_cases h : y.val.1 = 0
  · exact ⟨y.val.2, fac_snd_ne y h, by simp [lin, key, h, monicPart]⟩
  refine ⟨y.val.1, h, ?_⟩
  simp [lin, key, h, monicPart, mul_add, ← map_mul]

private theorem roots_key_count (y : Fac) (z : ℂ) :
    (lin y).roots.count z = if key y = some z then 1 else 0 := by
  obtain ⟨a,h,e⟩ := lin_split y
  rw [e, roots_C_mul _ h]
  cases key y with
  | none => simp [monicPart]
  | some w => simp [monicPart, Multiset.count_singleton, eq_comm]

private theorem roots_key_card (y : Fac) :
    (lin y).roots.card + (if key y = none then 1 else 0) = 1 := by
  obtain ⟨a,h,e⟩ := lin_split y
  rw [e, roots_C_mul _ h]
  cases key y <;> simp [monicPart]

private theorem counts_card (y : Label → Fac) :
    (facProd y univ).roots.card + Fintype.card {i // key (y i) = none} = 6 := by
  rw [Fintype.card_subtype, card_filter, facProd, roots_prod _ _ (facProd_ne _ _),
    Multiset.card_bind]
  change (∑ i, (lin (y i)).roots.card) + (∑ i, if key (y i) = none then 1 else 0) = 6
  rw [← sum_add_distrib]
  simp [roots_key_card, Label]

private theorem counts_some (y : Label → Fac) (z : ℂ) :
    (facProd y univ).roots.count z = Fintype.card {i // key (y i) = some z} := by
  rw [Fintype.card_subtype, card_filter, facProd, roots_prod _ _ (facProd_ne _ _),
    Multiset.count_bind]
  change (∑ i, (lin (y i)).roots.count z) = (∑ i, if key (y i) = some z then 1 else 0)
  simp_rw [roots_key_count]

theorem match_roots {y y' : Label → Fac} {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (he : C c * facProd y univ = C c' * facProd y' univ) :
    ∃ e : Equiv.Perm Label, ∀ i, key (y i) = key (y' (e i)) := by
  have hr := congrArg roots he
  rw [roots_C_mul _ hc, roots_C_mul _ hc'] at hr
  have eq (z : Option ℂ) :
      Fintype.card {i // key (y i) = z} = Fintype.card {i // key (y' i) = z} := by
    cases z with
    | none =>
      have h := counts_card y
      rw [hr] at h
      have h' := counts_card y'
      omega
    | some z => rw [← counts_some, ← counts_some, hr]
  let f := fun z => Fintype.equivOfCardEq (eq z)
  exact ⟨Equiv.ofFiberEquiv (f := key ∘ y) (g := key ∘ y') f,
     fun i => (Equiv.ofFiberEquiv_map (f := key ∘ y) (g := key ∘ y') f i).symm⟩

theorem match_anchor {y y' : Label → Fac} {i j : Label}
    (hy : y i = y' j) (e : Equiv.Perm Label)
    (he : ∀ k, key (y k) = key (y' (e k))) :
    ∃ e' : Equiv.Perm Label, e' i = j ∧ ∀ k, key (y k) = key (y' (e' k)) := by
  refine ⟨e.trans (Equiv.swap (e i) j), by simp, ?_⟩
  intro k
  rw [Equiv.trans_apply, he k, Equiv.swap_apply_def]
  have h : key (y' j) = key (y' (e i)) := by rw [← hy, he i]
  split_ifs with h₁ h₂ <;> simp_all only

theorem match_proportional {y y' : Label → Fac} {e : Equiv.Perm Label}
    (he : ∀ i, key (y i) = key (y' (e i))) (s : Block) :
    ∃ a : ℂ, facProd y s = C a * facProd y' (s.map e.toEmbedding) := by
  have one (i : Label) : ∃ a : ℂ, lin (y i) = C a * lin (y' (e i)) := by
    obtain ⟨a,_,h⟩ := lin_split (y i)
    obtain ⟨b,hb,h'⟩ := lin_split (y' (e i))
    exact ⟨a/b, by rw [h, he, h', ← mul_assoc, ← map_mul, div_mul_cancel₀ a hb]⟩
  choose a ha using one
  refine ⟨∏ i ∈ s, a i, ?_⟩
  simp_rw [facProd, prod_map, ha, prod_mul_distrib, map_prod]
  rfl


/-- Evaluation at a point of the complex projective line, up to a nonzero factor. -/
def test (w : Fac) : ℂ[X] →ₗ[ℂ] ℂ :=
  match key w with
  | none => lcoeff ℂ 6
  | some z => leval z

theorem test_zero (w : Fac) {q : ℂ[X]} (hq : q.natDegree ≤ 5) :
    test w (lin w * q) = 0 := by
  obtain ⟨a,_,he⟩ := lin_split w
  rw [he, test]
  cases key w with
  | none =>
    change (C a * 1 * q).coeff 6 = 0
    rw [mul_one, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  | some z => simp [monicPart]

theorem test_of_mem {w : Fac} {p : ℂ[X]} {y : Label → Fac} {c : ℂ}
    (he : p = C c * facProd y univ) (i : Label) (hi : y i = w) : test w p = 0 := by
  have he' : p = lin w * (C c * facProd y {i}ᶜ) := by
    rw [he, ← facProd_split y {i}, show facProd y {i} = lin w by simp [facProd, hi]]
    ring
  rw [he']
  apply test_zero
  apply (natDegree_C_mul_le _ _).trans
  apply (facProd_deg _ _).trans
  simp [card_compl, Label]

theorem has_factor {w : Fac} {p : ℂ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 6)
    (ht : test w p = 0) : ∃ q : ℂ[X], p = lin w * q ∧ q.natDegree ≤ 5 := by
  obtain ⟨a,ha,he⟩ := lin_split w
  rw [he]
  rw [test] at ht
  cases h : key w with
  | none =>
    rw [h] at ht
    change p.coeff 6 = 0 at ht
    refine ⟨C a⁻¹ * p, ?_, ?_⟩
    · simp [monicPart, ← mul_assoc, ← map_mul, ha]
    · apply (natDegree_C_mul_le _ _).trans
      by_contra! hn
      rw [show 6 = p.natDegree by omega] at ht
      exact leadingCoeff_ne_zero.mpr hp ht
  | some z =>
    rw [h] at ht
    change p.IsRoot z at ht
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ht
    have hne : q ≠ 0 := by rintro rfl; simp [hq] at hp
    refine ⟨C a⁻¹ * q, ?_, ?_⟩
    · rw [hq, monicPart, mul_comm (C a), mul_assoc, ← mul_assoc (C a), ← map_mul,
        mul_inv_cancel₀ ha, map_one, one_mul]
    · rw [hq, natDegree_mul (X_sub_C_ne_zero _) hne, natDegree_X_sub_C] at hd
      exact (natDegree_C_mul_le _ _).trans (by omega)

theorem factorize_with {w : Fac} {p : ℂ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 6)
    (ht : test w p = 0) : ∃ y : Label → Fac, ∃ c : ℂ, y 0 = w ∧ p = C c * facProd y univ := by
  obtain ⟨q,hq,dq⟩ := has_factor hp hd ht
  have hne : q ≠ 0 := by rintro rfl; simp [hq] at hp
  let s : Block := univ.erase 0
  have hs : 0 ∉ s := notMem_erase _ _
  have card : s.card = 5 := by simp [s, card_erase_of_mem, Label]
  obtain ⟨y,c,hc⟩ := factorize s q hne (by omega)
  refine ⟨Function.update y 0 w, c, Function.update_self _ _ _, ?_⟩
  have hi : insert 0 s = univ := insert_erase (mem_univ _)
  rw [← hi, facProd_update y s 0 hs, hq, hc]
  ring

end FR11.Sextic
