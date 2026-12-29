module

public import TR31.Packed

@[expose] public section
namespace TR31.Six
open TR31.Small Split Matrix

def cuts (t : ℕ) := t*6
def counts (a b : ℕ) (t : ℕ) := if t = 0 then a else b

def tagCol (d : Data) (i : ℕ) : Col 3 :=
  let c := col d 3 i
  {c with t := c.j/16, j := c.j%16}

def frames (d : Data) (n : ℕ) : Frame 3 ℤ :=
  fun (t,j,i,l) => frameData d 3 n (0,t*16+j,i,l)

def ok (d : Data) (h n a b m : ℕ) : Prop :=
  (∀ i : Fin m, StrictMono (row d 3 i) ∧ (∀ k, row d 3 i k < n) ∧
    (∀ t : Fin h, ∃ k, InBlock cuts (t.val+1) (row d 3 i k))) ∧
  (∀ j : Fin m, ColOK cuts h n (counts a b) (tagCol d j))

def testEntry (d : Data) (n i j : ℕ) : ℤ :=
  let c := tagCol d j
  let r := row d 3 i
  d3 (.of fun k l => if l = c.l then (if r k = c.i then 1 else 0)
    else if InBlock cuts c.t (r k) then 0 else frames d n (c.t,c.j,r k,l))

def good (d : Data) (n m : ℕ) : Bool :=
  allN (fun i => allN (fun j =>
    (testEntry d n i j % 251).toNat == unpack d.matrix i j) m) m

theorem check (d : Data) {h n a b m : ℕ}
    (hv : ok d h n a b m) (hm : good d n m = true)
    (hb : productTest (unpack d.matrix) (unpack d.inverse) m = true) :
    W 3 cuts h n (counts a b) m := by
  let r : Fin m → Row 3 := fun i => row d 3 i
  let c : Fin m → Col 3 := fun j => tagCol d j
  have hr (i) : RowOK cuts h n (r i) := by
    refine ⟨(hv.1 i).1,(hv.1 i).2.1,?_⟩
    rintro (_|t) ht hu
    · omega
    · exact (hv.1 i).2.2 ⟨t,by omega⟩
  refine ⟨r,c,hr,hv.2,frames d n,?_⟩
  let φ := Int.castRingHom (ZMod 251)
  have he : φ.mapMatrix (mat cuts (frames d n) r c) = asMat (unpack d.matrix) m := by
    ext i j
    have ht := (allN_iff _ _).mp ((allN_iff _ _).mp hm i) j
    rw [beq_iff_eq] at ht
    change φ (entry cuts (frames d n) (r i) (c j)) = (unpack d.matrix i j : ZMod 251)
    have he' : entry cuts (frames d n) (r i) (c j) = testEntry d n i j := det_fin_three _
    rw [he',← ht,← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact (ZMod.intCast_mod _ 251).symm
  intro hz
  apply test_sound hb
  rw [← he,← RingHom.map_det,hz,map_zero]

end TR31.Six
