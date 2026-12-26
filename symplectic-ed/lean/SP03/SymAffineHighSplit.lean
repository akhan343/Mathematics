module
public import SP03.SymAffineHighData

/-! Factor the representatives in the two high affine lists. The first
letter of each full-length word is an invariant. Shorter words already
belong to the preceding filtered space. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open Series.Gauge.Plane.Pole.Compress MvPolynomial Module
open _root_.SP03.SymmetricCut.Compressed.Pencil
open SymHidden (row)
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem get_slice (a : Array ℕ) (m n i : ℕ) (h : i < (slice a m n).length) :
    (slice a m n)[i] = row a (m+i) := by
  have e : m+i < a.size := by simp only [slice,List.length_take,List.length_drop,
    Array.length_toList] at h; omega
  simp only [slice,List.getElem_take,List.getElem_drop,Array.getElem_toList,
    row,getElem?_pos a (m+i) e,Option.getD_some]

theorem head_digit {m n t : ℕ} (e : headCheck m n t = true)
    (j : Fin 1854) (lo : m ≤ j.val) (hi : j.val < n) :
    row Words.low (1569+j.val) % 4096 = 64*t := by
  have h : j.val-m < (slice Words.low (1569+m) (n-m)).length := by
    simp only [slice,List.length_take,List.length_drop,Array.length_toList,Words.sizes.1]
    omega
  have a := beq_iff_eq.mp (List.all_eq_true.mp e _ (List.getElem_mem h))
  rwa [get_slice,show 1569+m+(j.val-m) = 1569+j.val by omega] at a

theorem next_digit {a : Array ℕ} {m n b r c j : ℕ} (e : nextCheck a m n b r c = true)
    (lo : m ≤ j) (hi : j < n) (ha : n ≤ a.size) (hb : b+(n-m) ≤ 3423) :
    row a j = r * row Words.low (b+(j-m)) + c := by
  have h : j-m < ((slice a m (n-m)).zip (slice Words.low b (n-m))).length := by
    simp only [slice,List.length_zip,List.length_take,List.length_drop,Array.length_toList,
      Words.sizes.1]
    omega
  have t := beq_iff_eq.mp (List.all_eq_true.mp e _ (List.getElem_mem h))
  simp only [List.getElem_zip,get_slice,Nat.add_sub_of_le lo] at t
  exact t

def lead (j : ℕ) : Fin 11 :=
  if j<6 then 5 else if j<199 then 4 else if j<434 then 3 else
  if j<714 then 2 else if j<1042 then 1 else 0

theorem digits (j : Fin 1854) : row Words.low (1569+j.val) % 4096 =
    if j.val < 1421 then 64*((lead j.val).val+1) else 0 := by
  by_cases h : j.val < 1421
  · rw [ite_eq_left h]
    unfold lead
    split_ifs
    · exact head_digit head5 j (by omega) (by omega)
    · exact head_digit head4 j (by omega) (by omega)
    · exact head_digit head3 j (by omega) (by omega)
    · exact head_digit head2 j (by omega) (by omega)
    · exact head_digit head1 j (by omega) (by omega)
    exact head_digit head0 j (by omega) (by omega)
  rw [ite_eq_right h]
  exact head_digit headLow j (by omega) j.isLt

theorem lead_small (j : ℕ) : (lead j).val < 8 := by unfold lead; split_ifs <;> decide

theorem skip (d w : ℕ) (h : w % 64 = 0) :
    decode (d+1) w = decode d (w/64) := by rw [decode,ite_eq_left h]

theorem first (d w : ℕ) (i : Fin 11) (hi : i.val < 8) (e : w%64 = i.val+1) :
    decode (d+1) w = Marked.anchor i :: decode d (w/64) := by
  rw [decode,ite_eq_right (by omega : w%64 ≠ 0)]
  congr 1
  apply Fin.ext
  simp only [Marked.anchor,ite_eq_left hi]
  omega

theorem anchor_image (i : Fin 11) (y : S) :
    image (X (Marked.anchor i) * y) = g i * image y := by
  change π (q _) = _
  rw [map_mul]
  exact Residue.P_fixed two _ (fixed i) _

theorem prior (d w : ℕ) : image (word (decode d w)) ∈ sector d := by
  have t := F_mono q (decode_length d w) (prod_in q (decode d w))
  exact ⟨_,t,congrArg π (word_read _).symm⟩

theorem drop_digit (j : Fin 1854) : row Words.low (1569+j.val) % 64 = 0 := by
  have t := digits j
  split at t <;> omega

theorem four_in (j : Fin 1854) : image (four j) ∈ sector 4 := by
  let w := row Words.low (1569+j.val)
  change image (word (decode 5 w)) ∈ _
  rw [skip 4 w (drop_digit j)]
  exact prior _ _

theorem four_prior (j : Fin 1854) (h : 1421 ≤ j.val) : image (four j) ∈ sector 3 := by
  let w := row Words.low (1569+j.val)
  have e : w%4096=0 := by simpa only [ite_eq_right (not_lt.mpr h)] using digits j
  change image (word (decode 5 w)) ∈ _
  rw [skip 4 _ (by omega : w%64=0),skip 3 _ (by omega : (w/64)%64=0)]
  exact prior _ _

theorem four_split (j : Fin 1854) (h : j.val < 1421) :
    ∃ y ∈ sector 3, image (four j) = g (lead j.val) * y := by
  let w := row Words.low (1569+j.val)
  have e : w%4096=64*((lead j.val).val+1) := by simpa only [ite_eq_left h] using digits j
  refine ⟨_,prior 3 (w/64/64),?_⟩
  change image (word (decode 5 w)) = _
  rw [skip 4 _ (by omega : w%64=0),first 3 _ _ (lead_small j.val) (by omega)]
  exact anchor_image _ _

#print axioms four_split
end SP03.SymAffine.High
end
