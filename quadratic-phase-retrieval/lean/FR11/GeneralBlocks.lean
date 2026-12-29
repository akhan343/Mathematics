module

public import FR11.GeneralPauli

/-!
# Quaternionic anti-diagonal measurements for every even dimension

Split a complex vector into two-coordinate blocks. For each block
anti-diagonal take three real tests and, away from the endpoints, a
fourth. The first nonzero block supplies a pivot for recovery.
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Blocks

open Pauli

variable {d n : ℕ}

def a (i : Fin n) : Fin (n+n) := i.castAdd n
def b (i : Fin n) : Fin (n+n) := i.natAdd n

/-- Test matrices on one unordered pair of two-coordinate blocks. -/
def tests (i j : Fin n) : Family ℂ (n+n) 4 :=
  ![pair 1 (a i) (a j) - pair 1 (b j) (b i),
    pair 1 (a i) (b j) + pair 1 (a j) (b i),
    pair (-I) (a i) (b j) + pair (-I) (a j) (b i),
    pair (-I) (a i) (a j) - pair (-I) (b j) (b i)]

theorem tests_hermitian (i j : Fin n) (r : Fin 4) : (tests i j r).IsHermitian := by
  fin_cases r <;> simp [tests, IsHermitian, pair, add_comm]

def Dead (H : Mat (n+n)) (i j : Fin n) : Prop :=
  H (a i) (a j) = 0 ∧ H (a i) (b j) = 0 ∧
  H (b i) (a j) = 0 ∧ H (b i) (b j) = 0

variable {H : Mat (n+n)} {i j k : Fin n}

theorem Dead.reverse (hh : H.IsHermitian) (h : Dead H i j) : Dead H j i :=
  ⟨zero_reverse hh h.1, zero_reverse hh h.2.2.1, zero_reverse hh h.2.1,
    zero_reverse hh h.2.2.2⟩

theorem Dead.tests_zero (hh : H.IsHermitian) (h : Dead H i j) (r : Fin 4) :
    trace (tests i j r * H) = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := Dead.reverse hh h
  obtain ⟨h5,h6,h7,h8⟩ := h
  fin_cases r <;> simp [tests,add_mul,sub_mul,h1,h2,h3,h4,h5,h6,h7,h8]

theorem pivot {x y : Fin d → ℂ} {r p q : Fin d}
    (hn : x r ≠ 0 ∨ y r ≠ 0)
    (hr : (lift x - lift y) r r = 0)
    (hp : (lift x - lift y) p r = 0) (hq : (lift x - lift y) r q = 0) :
    (lift x - lift y) p q = 0 := by
  have hx : x r ≠ 0 := by
    rcases hn with h | h
    · exact h
    intro he
    simp [he,h] at hr
  have he : x r * star (x r) * (lift x - lift y) p q = 0 := by
    simp only [Matrix.sub_apply,lift_apply] at hr hp hq ⊢
    linear_combination x p * star (x r) * hq + y r * star (y q) * hp - y p * star (y q) * hr
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hx (star_ne_zero.mpr hx))

variable {x y : Fin (n+n) → ℂ}

def Active (x y : Fin (n+n) → ℂ) (i : Fin n) : Prop :=
  (x (a i) ≠ 0 ∨ y (a i) ≠ 0) ∨ (x (b i) ≠ 0 ∨ y (b i) ≠ 0)

theorem dead_of_inactive (h : ¬ Active x y i) (j : Fin n) : Dead (lift x - lift y) i j := by
  simp [Active] at h
  simp [Dead,h]

theorem dead_through (hk : Active x y k) (hkk : Dead (lift x - lift y) k k)
    (hi : Dead (lift x - lift y) k i) (hj : Dead (lift x - lift y) k j) :
    Dead (lift x - lift y) i j := by
  have h := Dead.reverse ((lift_hermitian x).sub (lift_hermitian y)) hi
  rcases hk with hk | hk
  · exact ⟨pivot hk hkk.1 h.1 hj.1,pivot hk hkk.1 h.1 hj.2.1,
      pivot hk hkk.1 h.2.2.1 hj.1,pivot hk hkk.1 h.2.2.1 hj.2.1⟩
  · exact ⟨pivot hk hkk.2.2.2 h.2.1 hj.2.2.1,pivot hk hkk.2.2.2 h.2.1 hj.2.2.2,
      pivot hk hkk.2.2.2 h.2.2.2 hj.2.2.1,pivot hk hkk.2.2.2 h.2.2.2 hj.2.2.2⟩

theorem diagonal_dead
    (h : ∀ r : Fin 3, trace (tests i i r.castSucc * (lift x - lift y)) = 0) :
    Dead (lift x - lift y) i i ∧ x (a i) * y (b i) - x (b i) * y (a i) = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [tests,sub_mul,add_mul] at h0 h1 h2
  obtain ⟨ha,hb,hc,hw⟩ := principal_of_tests (x := x) (y := y) (i := a i) (j := b i)
    (by simp [sub_mul]; linear_combination h0/2)
    (by simpa using h1)
    (by simpa using h2)
  exact ⟨⟨ha,hc,zero_reverse ((lift_hermitian x).sub (lift_hermitian y)) hc,hb⟩,hw⟩

theorem off_dead
    (hw : x (a i) * y (b i) - x (b i) * y (a i) = 0)
    (h : ∀ r : Fin 3, trace (tests i j r.castSucc * (lift x - lift y)) = 0)
    (h3 : trace (tests i j 3 * (lift x - lift y)) = 0) :
    Dead (lift x - lift y) i j := by
  apply cross_of_tests ((lift_hermitian x).sub (lift_hermitian y)) _ (h 0) h3 (h 1) (h 2)
  simpa only [hw,neg_zero,zero_mul] using minor x y (a i) (b i) (a j) (b j)

def pairs (n s : ℕ) := Finset.univ.filter fun z : Fin n × Fin n =>
  z.1 ≤ z.2 ∧ z.1.val + z.2.val = s

def total (n s : ℕ) (r : Fin 4) : Mat (n+n) :=
  ∑ z ∈ pairs n s, tests z.1 z.2 r

theorem total_hermitian (n s : ℕ) (r : Fin 4) : (total n s r).IsHermitian := by
  rw [IsHermitian,total,conjTranspose_sum]
  exact Finset.sum_congr rfl fun _ _ => (tests_hermitian _ _ _).eq

def family (n : ℕ) : Family ℂ (n+n) (3*(2*n-1)+(2*n-3)) :=
  Fin.append (fun t : Fin (3*(2*n-1)) =>
      let z : Fin 3 × Fin (2*n-1) := finProdFinEquiv.symm t
      total n z.2.val z.1.castSucc)
    (fun s : Fin (2*n-3) => total n (s.val+1) 3)

theorem family_hermitian (r : Fin (3*(2*n-1)+(2*n-3))) : (family n r).IsHermitian := by
  cases r using Fin.addCases with
  | left t => rw [family,Fin.append_left]; exact total_hermitian _ _ _
  | right s => rw [family,Fin.append_right]; exact total_hermitian _ _ _

theorem first_three (hm : linearMeasurement (family n) H = 0)
    (i j : Fin n) (r : Fin 3) : trace (total n (i.val+j.val) r.castSucc * H) = 0 := by
  let s : Fin (2*n-1) := ⟨i.val + j.val,by omega⟩
  let t := finProdFinEquiv (r,s)
  have h : trace (family n (t.castAdd (2*n-3)) * H) = 0 := congrFun hm _
  rw [family,Fin.append_left] at h
  simp only [t,Equiv.symm_apply_apply] at h
  exact h

theorem fourth (hm : linearMeasurement (family n) H = 0)
    (hij : i < j) : trace (total n (i.val+j.val) 3 * H) = 0 := by
  let s : Fin (2*n-3) := ⟨i.val + j.val - 1,by omega⟩
  have h : trace (family n (s.natAdd (3*(2*n-1))) * H) = 0 := congrFun hm _
  rw [family,Fin.append_right,show s.val + 1 = i.val+j.val by unfold s; simp; omega] at h
  exact h

theorem extract (hh : H.IsHermitian) (hij : i ≤ j)
    (hd : ∀ k l : Fin n, k ≤ l → k.val+l.val = i.val+j.val → k ≠ i → Dead H k l)
    {r : Fin 4} (ht : trace (total n (i.val+j.val) r * H) = 0) :
    trace (tests i j r * H) = 0 := by
  rw [total,Matrix.sum_mul,trace_sum,Finset.sum_eq_single (i,j)] at ht
  · exact ht
  · rintro ⟨k,l⟩ hp hn
    simp only [pairs,Finset.mem_filter] at hp
    have hk : k ≠ i := by
      intro he
      have hl : l = j := Fin.ext (by omega)
      exact hn (Prod.ext he hl)
    exact Dead.tests_zero hh (hd k l hp.2.1 hp.2.2 hk) _
  · simp [pairs,hij]

theorem dead_all (hm : linearMeasurement (family n) (lift x - lift y) = 0)
    (hk : Active x y k) (hl : ∀ i, i < k → ¬ Active x y i) :
    ∀ i j, Dead (lift x - lift y) i j := by
  have hh := (lift_hermitian x).sub (lift_hermitian y)
  have hd (i j : Fin n) (hij : i ≤ j) (he : i.val+j.val = k.val+k.val) (hne : i ≠ k) :
      Dead (lift x - lift y) i j := dead_of_inactive (hl i (by omega)) j
  obtain ⟨hkk,hw⟩ := diagonal_dead (fun r => extract hh le_rfl hd (first_three hm k k r))
  have hrow (l : Fin n) : Dead (lift x - lift y) k l := by
    induction l using WellFoundedLT.induction with
    | ind l ih =>
      rcases lt_trichotomy l k with hlt|heq|hgt
      · exact Dead.reverse hh (dead_of_inactive (hl l hlt) k)
      · exact heq.symm ▸ hkk
      have hinner (i j : Fin n) (hij : i ≤ j) (he : i.val+j.val = k.val+l.val)
          (hne : i ≠ k) : Dead (lift x - lift y) i j := by
        by_cases hi : i < k
        · exact dead_of_inactive (hl i hi) j
        · exact dead_through hk hkk (ih i (by omega)) (ih j (by omega))
      exact off_dead hw (fun r => extract hh hgt.le hinner (first_three hm k l r))
        (extract hh hgt.le hinner (fourth hm hgt))
  exact fun i j => dead_through hk hkk (hrow i) (hrow j)

theorem retrieves : Retrieves (family n) := by
  classical
  intro x y he
  have hm : linearMeasurement (family n) (lift x - lift y) = 0 := by
    rw [map_sub,linearMeasurement_lift,linearMeasurement_lift,he,sub_self]
  let S := Finset.univ.filter (Active x y)
  have hd : ∀ i j, Dead (lift x - lift y) i j := by
    by_cases hs : S.Nonempty
    · obtain ⟨k,hk,hl⟩ := Finset.exists_min_image _ Fin.val hs
      apply dead_all hm (Finset.mem_filter.mp hk).2
      exact fun i hi h => hi.not_ge (hl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · exact fun i j => dead_of_inactive (fun h => hs
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩) j
  apply lift_eq_iff_phase.mp
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · exact (hd _ _).1
  · exact (hd _ _).2.1
  · exact (hd _ _).2.2.1
  · exact (hd _ _).2.2.2

theorem feasible : Feasible ℂ (n+n) (3*(2*n-1)+(2*n-3)) :=
  ⟨family n,family_hermitian,retrieves⟩

end FR11.Blocks

namespace FR11

theorem complex_even_upper {d : ℕ} (he : Even d) (hd : 4 ≤ d) :
    minimum ℂ d ≤ 4*d-6 := by
  obtain ⟨n,rfl⟩ := he
  exact (minimum_le (Blocks.feasible (n := n))).trans (by omega)

end FR11
