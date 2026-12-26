module
public import SP03.SymAffineHighSplit

/-! The 1569 retained quintics consist of 148 products by the second
invariant and 1421 by the first. The 220 retained sextics are products
of the first invariant by the final 220 full-length quintics. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open Series.Gauge.Plane.Pole.Compress MvPolynomial Module
open _root_.SP03.SymmetricCut.Compressed.Pencil
open SymHidden (row)
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem attach (a b : ℕ) (i : Fin 11) (hi : i.val < 8) (e : a = b + (i.val+1))
    (f : b%64=0) :
    image (word (decode 5 a)) = g i * image (word (decode 5 b)) := by
  rw [first 4 _ i hi (by omega),skip 4 _ f,show a/64 = b/64 by omega]
  exact anchor_image _ _

theorem extract0 (j : Fin 1854) (t : Fin 3423) (h : j.val < 1421) (e : t.val = 148+j.val) :
    image (low t) = g 0 * image (four j) := by
  have r := next_digit (j:=t.val) five0 (by omega) (by omega)
    (by rw [Words.sizes.1]; decide) (by decide)
  rw [one_mul,show 1569+(t.val-148) = 1569+j.val by omega] at r
  exact attach _ _ 0 (by decide) r (drop_digit j)

theorem extract1 (j : Fin 1854) (t : Fin 3423) (h : t.val < 148) (e : j.val = 894+t.val) :
    image (low t) = g 1 * image (four j) := by
  have r := next_digit (j:=t.val) five1 (Nat.zero_le _) h
    (by rw [Words.sizes.1]; decide) (by decide)
  rw [one_mul,show 2463+(t.val-0) = 1569+j.val by omega] at r
  exact attach _ _ 1 (by decide) r (drop_digit j)

theorem extract6 (t : Size) (j : Fin 3423) (e : j.val = 1349+t.val) :
    image (high t) = g 0 * image (low j) := by
  have r := next_digit (j:=t.val) six0 (Nat.zero_le _) t.isLt
    (by rw [Words.sizes.2.1]) (by decide)
  rw [Nat.sub_zero,← e] at r
  let a := row Words.high t.val
  let b := row Words.low j.val
  change a = 64*b+1 at r
  change image (word (decode 6 a)) = g 0 * image (word (decode 5 b))
  rw [first 5 a 0 (by decide) (by simp; omega),show a/64 = b by omega]
  exact anchor_image _ _

theorem low_prior (j : Fin 3423) (h : 1569 ≤ j.val) : image (low j) ∈ sector 4 := by
  let t : Fin 1854 := ⟨j.val-1569,by omega⟩
  have e : j = ⟨1569+t.val,by omega⟩ := Fin.ext (by simp [t]; omega)
  rw [e]
  exact four_in t

def lead5 (j : ℕ) : Fin 11 := if j < 148 then 1 else 0

theorem low_split (j : Fin 3423) (h : j.val < 1569) :
    ∃ y ∈ sector 4, image (low j) = g (lead5 j.val) * y := by
  unfold lead5
  split
  · exact ⟨_,four_in ⟨894+j.val,by omega⟩,extract1 _ _ (by omega) rfl⟩
  exact ⟨_,four_in ⟨j.val-148,by omega⟩,extract0 _ _ (by simp; omega) (by simp; omega)⟩

#print axioms low_split
#print axioms extract6
end SP03.SymAffine.High
end
