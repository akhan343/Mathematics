module
public import SP03.SectionRank

/-! The second, smaller rank-two certificate uses the prime 3. -/
@[expose] public section
noncomputable section
namespace SP03.Projective.Ternary
open Matrix
set_option synthInstance.maxSize 512
abbrev F := ZMod 3
abbrev H := HIndex 2
abbrev W2 := H × H
abbrev W3 := H × W2
abbrev W4 := H × W3
abbrev W5 := H × W4

def data : Mat 2 F := fromBlocks !![0,1;-1,0] !![0,1;1,0] !![0,1;0,0] !![0,0;-1,0]
def red : ZData 2 →+* F :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => data i.1 i.2)
theorem red_symbols : (symbols 2).map red = data := by
  ext i j
  simp [symbols,red]

theorem red_surjective : Function.Surjective red := by
  intro v
  exact ⟨(v.val : ZData 2),by rw [map_natCast,ZMod.natCast_zmod_val]⟩

abbrev O := ORows (symbols 2)
abbrev Q := QRows (symbols 2)
abbrev A2 := allRows 2
abbrev A3 := grow A2
abbrev A4 := grow A3
abbrev A5 := grow A4
abbrev last : H := some (.inr 1,.inr 1)
abbrev C2 := cut A2 none last
abbrev C3 := cut A3 none last
abbrev C4 := cut A4 none last
abbrev C5 := cut A5 none last

theorem line (v : H → F) (h : Null red O v) (i : OrbitRow 2) :
    ∑ k : Entry 2, orbitEntry data i k.1 k.2 * v (some k) = 0 := by
  have t := h i
  rw [Fintype.sum_option] at t
  have eq (k : Entry 2) :
      red (O i (some k)) = orbitEntry data i k.1 k.2 := by
    change ((orbitEntry (symbols 2) i).map red) k.1 k.2 = _
    rw [map_orbit,red_symbols]
  simpa only [eq,show O i none = 0 from rfl,map_zero,zero_mul,zero_add] using t

theorem pair (v : W2 → F) (h : Null red Q v) (r : QuadRow 2) :
    ∑ i, ∑ j, quad data r (Pi.single i 1) (Pi.single j 1) * v (i,j) = 0 := by
  have t := h r
  rw [Fintype.sum_prod_type] at t
  simpa only [Q,QRows,of_apply,map_quad,red_symbols,map_single] using t

theorem parts {v : W2 → F} (h : Null red C2 v) :
    Null red Q v ∧
    (∀ i j, v (i,j) = v (j,i)) ∧
    ∀ i, Null red O (fun j => v (i,j)) ∧ v (i,none) = v (i,last) := by
  obtain ⟨g,z⟩ := null_cut h
  obtain ⟨q,p⟩ := null_stack.mp g
  obtain ⟨o,s⟩ := null_stack.mp p
  have e (i j) : v (i,j) = v (j,i) := null_exchange s (i,j)
  exact ⟨q,e,fun i => ⟨null_times o i,(e i none).trans ((z i).trans (e last i))⟩⟩

end SP03.Projective.Ternary
end
