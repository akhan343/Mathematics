module

public import FR11.GeneralPauli

/-!
# Explicit Gaussian integer measurements in arbitrary complex dimension

Use two moments on each nontrivial anti-diagonal and one on each of
the two endpoints. Any nonzero kernel matrix has rank at least three.
This stronger property is sufficient for the exhibited family. It is
not imposed on arbitrary phase-retrieving collections.
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Hankel

open Pauli

variable {d s : ℕ}

abbrev Point (d : ℕ) := Fin d × Fin d

def idx (p : Point d) : ℕ := p.1.val + p.2.val

def weight (p : Point d) : ℂ := I * ((p.1.val : ℂ) - p.2.val)

def test (d s : ℕ) (w : Point d → ℂ) : Mat d :=
  Matrix.of fun i j => if idx (j,i) = s then w (j,i) else 0

def family (d : ℕ) : Family ℂ d ((2*d-1)+(2*d-3)) :=
  Fin.append (fun i : Fin (2*d-1) => test d i.val (fun _ => 1))
    (fun i : Fin (2*d-3) => test d (i.val + 1) weight)

theorem family_hermitian (j : Fin ((2*d-1)+(2*d-3))) : (family d j).IsHermitian := by
  cases j using Fin.addCases with
  | left j =>
    rw [family,Fin.append_left]
    apply IsHermitian.ext
    intro i k
    simp [test,idx,add_comm i.val k.val]; split <;> simp_all
  | right j =>
    rw [family,Fin.append_right]
    apply IsHermitian.ext
    intro i k
    simp [test,idx,weight,add_comm i.val k.val]; split <;> simp_all; ring

theorem weight_ne {p q : Point d} (hne : p ≠ q) (hs : idx p = idx q) :
    weight p ≠ weight q := by
  intro he
  have hh := mul_left_cancel₀ I_ne_zero he
  have h : (p.1.val : ℂ) + q.2.val = (q.1.val : ℂ) + p.2.val := by
    linear_combination hh
  have ho : p.1.val + q.2.val = q.1.val + p.2.val := by exact_mod_cast h
  unfold idx at hs
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def supp (H : Mat d) (s : ℕ) :=
  Finset.univ.filter fun p : Point d => idx p = s ∧ H p.1 p.2 ≠ 0

theorem mem_supp {H : Mat d} {p : Point d} :
    p ∈ supp H s ↔ idx p = s ∧ H p.1 p.2 ≠ 0 := by
  simp [supp]

theorem trace_test (H : Mat d) (w : Point d → ℂ) (s : ℕ) :
    trace (test d s w * H) = ∑ p ∈ supp H s, H p.1 p.2 * w p := by
  rw [trace_mul_comm,trace]
  simp only [diag_apply,Matrix.mul_apply,test,of_apply]
  conv_lhs =>
    change ∑ i, ∑ j, (fun p : Point d => H p.1 p.2 * if idx p = s then w p else 0) (i,j)
    rw [← Fintype.sum_prod_type (fun p : Point d => H p.1 p.2 * if idx p = s then w p else 0)]
  rw [← Finset.sum_subset (Finset.subset_univ (supp H s))]
  · exact Finset.sum_congr rfl fun p hp => by simp [(mem_supp.mp hp).1]
  · intro p _ hp
    rw [mem_supp] at hp
    by_cases h : idx p = s
    · simp [show H p.1 p.2 = 0 by by_contra he; exact hp ⟨h,he⟩]
    · simp [h]

theorem earlier_pair {H : Mat d} (he : ∀ i j, i.val + j.val < s → H i j = 0)
    {p q : Point d} (hp : idx p = s) (hq : idx q = s) (hne : p ≠ q) :
    H p.1 q.2 * H q.1 p.2 = 0 := by
  unfold idx at hp hq
  have hn : p.1.val ≠ q.1.val := fun ha =>
    hne (Prod.ext (Fin.ext ha) (Fin.ext (by omega)))
  apply mul_eq_zero.mpr
  by_cases h : p.1.val + q.2.val < s
  · exact Or.inl (he _ _ h)
  · exact Or.inr (he _ _ (by omega))

theorem earlier_cycle {H : Mat d} (he : ∀ i j, i.val + j.val < s → H i j = 0)
    {p q r : Point d} (hp : idx p = s) (hq : idx q = s) (hr : idx r = s) (hne : p ≠ q) :
    H p.1 q.2 * H q.1 r.2 * H r.1 p.2 = 0 := by
  unfold idx at hp hq hr
  have hn : p.1.val ≠ q.1.val := fun ha =>
    hne (Prod.ext (Fin.ext ha) (Fin.ext (by omega)))
  by_cases h : p.1.val + q.2.val < s
  · rw [he _ _ h, zero_mul,zero_mul]
  by_cases h' : q.1.val + r.2.val < s
  · rw [he _ _ h', mul_zero,zero_mul]
  · rw [he _ _ (by omega : r.1.val + p.2.val < s),mul_zero]

theorem three_entries {H : Mat d} (he : ∀ i j, i.val + j.val < s → H i j = 0)
    {p q r : Point d} (hp : p ∈ supp H s) (hq : q ∈ supp H s) (hr : r ∈ supp H s)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : 3 ≤ H.rank := by
  obtain ⟨hp,hp'⟩ := mem_supp.mp hp
  obtain ⟨hq,hq'⟩ := mem_supp.mp hq
  obtain ⟨hr,hr'⟩ := mem_supp.mp hr
  let K : Mat 3 := H.submatrix ![p.1,q.1,r.1] ![p.2,q.2,r.2]
  have hdet : K.det = H p.1 p.2 * H q.1 q.2 * H r.1 r.2 := by
    rw [det_fin_three]
    simp [K]
    linear_combination
      -H p.1 p.2 * earlier_pair he hq hr hqr
      -H r.1 r.2 * earlier_pair he hp hq hpq
      +earlier_cycle he hp hq hr hpq
      +earlier_cycle he hp hr hq hpr
      -H q.1 q.2 * earlier_pair he hp hr hpr
  have hunit : IsUnit K := by
    rw [Matrix.isUnit_iff_isUnit_det,hdet,isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero hp' hq') hr'
  have hk := K.rank_of_isUnit hunit
  rw [Fintype.card_fin] at hk
  rw [← hk]
  exact H.rank_submatrix_le _ _

theorem no_first {H : Mat d} (hr : H.rank ≤ 2) (hm : linearMeasurement (family d) H = 0)
    (he : ∀ i j, i.val + j.val < s → H i j = 0) {p : Point d} (hp : p ∈ supp H s) : False := by
  have hs := (mem_supp.mp hp).1
  have hn := (mem_supp.mp hp).2
  unfold idx at hs
  let i : Fin (2*d-1) := ⟨s,by omega⟩
  have hc : trace (family d (i.castAdd (2*d-3)) * H) = 0 := congrFun hm _
  rw [family, Fin.append_left,trace_test] at hc
  change ∑ q ∈ supp H s, H q.1 q.2 * 1 = 0 at hc
  by_cases hu : ∀ q ∈ supp H s, q = p
  · rw [Finset.sum_eq_single p (fun q hq hn => (hn (hu q hq)).elim) (by simp [hp]),
      mul_one] at hc
    exact hn hc
  push Not at hu
  obtain ⟨q,hq,hne⟩ := hu
  have heq : supp H s = {p,q} := by
    apply Finset.Subset.antisymm
    · intro r h
      by_contra hf
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf
      have hh := three_entries he hp hq h (Ne.symm hne) (Ne.symm hf.1) (Ne.symm hf.2)
      omega
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
  have hs' := (mem_supp.mp hq).1
  have hidx : p.1.val ≠ q.1.val := by
    unfold idx at hs'
    intro h
    exact hne (Prod.ext (Fin.ext h.symm) (Fin.ext (by omega)))
  let j : Fin (2*d-3) := ⟨s-1,by unfold idx at hs'; omega⟩
  have him : trace (family d (j.natAdd (2*d-1)) * H) = 0 := congrFun hm _
  rw [family,Fin.append_right,trace_test,show j.val+1 = s by
    change s-1+1 = s
    unfold idx at hs'
    omega] at him
  rw [heq,Finset.sum_pair (Ne.symm hne)] at him hc
  have hz : H p.1 p.2 * (weight p - weight q) = 0 := by
    linear_combination him - weight q * hc
  exact mul_ne_zero hn (sub_ne_zero.mpr (weight_ne (Ne.symm hne) (hs.trans hs'.symm))) hz

theorem kernel_rank {H : Mat d} (hm : linearMeasurement (family d) H = 0)
    (hn : H ≠ 0) : 3 ≤ H.rank := by
  by_contra! hb
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let S := Finset.univ.filter fun p : Point d => H p.1 p.2 ≠ 0
  have hu : S.Nonempty := ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨p,hp,he⟩ := Finset.exists_min_image _ idx hu
  have he' (k l : Fin d) (h : k.val + l.val < idx p) : H k l = 0 :=
    by_contra fun hn => h.not_ge (he (k,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  exact no_first (by omega) hm he' (mem_supp.mpr ⟨rfl,(Finset.mem_filter.mp hp).2⟩)

theorem retrieves : Retrieves (family d) := by
  intro x y he
  have hm : linearMeasurement (family d) (lift x - lift y) = 0 := by
    rw [map_sub,linearMeasurement_lift,linearMeasurement_lift,he,sub_self]
  apply lift_eq_iff_phase.mp
  apply sub_eq_zero.mp
  by_contra hn
  have h := kernel_rank hm hn
  have hh := differenceCone_rank (show lift x - lift y ∈ differenceCone ℂ d from ⟨_,_,rfl⟩)
  omega

theorem feasible : Feasible ℂ d ((2*d-1)+(2*d-3)) :=
  ⟨family d,family_hermitian,retrieves⟩

end FR11.Hankel

namespace FR11

theorem complex_upper {d : ℕ} (hd : 2 ≤ d) : minimum ℂ d ≤ 4*d-4 :=
  (minimum_le (Hankel.feasible (d := d))).trans (by omega)

end FR11
