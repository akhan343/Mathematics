module
public import SP03.FlowOrbitAsymmetric
/-! A degree twenty separable polynomial indexing the asymmetric orbit labels. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.Asymmetric
open Polynomial
variable (K : Type) [Field K]
def selector : K[X] :=
  (C 1*X+C 667)*
  (C 1*X^14+C 5*X^13+C 362*X^12+C 13*X^11+C 285*X^10+C 59*X^9+C 835*X^8+C 818*X^7+C 400*X^6+C 402*X^5+C 939*X^4+C 929*X^3+C 676*X^2+C 513*X+C 122)*
  (C 1*X^5+C 827*X^4+C 353*X^3+C 566*X^2+C 689*X+C 950)
set_option maxHeartbeats 12000000
theorem degree_twenty : (selector K).natDegree = 20 := by
  unfold selector
  compute_degree!
variable [CharP K 1009]
theorem squarefree_twenty : (selector K).Separable := by
  rw [separable_def]
  refine ⟨930*X^18+135*X^17+231*X^16+998*X^15+807*X^14+486*X^13+773*X^12+662*X^11+941*X^10+644*X^9+157*X^8+29*X^7+175*X^6+141*X^5+331*X^4+169*X^3+922*X^2+226*X+741,
    458*X^19+872*X^18+950*X^17+876*X^16+937*X^15+118*X^14+400*X^13+364*X^12+397*X^11+140*X^10+559*X^9+686*X^8+174*X^7+541*X^6+959*X^5+308*X^4+342*X^3+638*X^2+285*X+216,?_⟩
  have hz : (1009 : K[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K[X] 1009
  let Q : K[X] :=
    10*X^38+14327*X^37+5114576*X^36+39360871*X^35+
    1710304673*X^34+3615811893*X^33+6580002593*X^32+9981703351*X^31+
    16883906727*X^30+22698375363*X^29+31587896343*X^28+37564822312*X^27+
    47787663088*X^26+51591172624*X^25+58042080473*X^24+61071838621*X^23+
    62845354878*X^22+59392842729*X^21+58747974290*X^20+56847140963*X^19+
    53504793562*X^18+50951402256*X^17+53013399662*X^16+52618539873*X^15+
    49449363036*X^14+49830047773*X^13+49596863228*X^12+44450649762*X^11+
    38573997799*X^10+35232421526*X^9+29688119111*X^8+23212827641*X^7+
    17167593398*X^6+12218986335*X^5+8038434654*X^4+4580618042*X^3+
    2041630585*X^2+709281232*X+138386675
  calc
    _ = 1 + 1009*Q := by
      simp only [selector, derivative_mul,map_add,derivative_C,derivative_X,derivative_pow,Q]
      simp only [map_one,map_ofNat,Nat.cast_ofNat]
      ring
    _ = 1 := by rw [hz,zero_mul,add_zero]

theorem roots_twenty [IsAlgClosed K] :
    ∃ f : Fin 20 → K, Function.Injective f ∧ ∀ i, (selector K).IsRoot (f i) := by
  classical
  have h : (selector K).roots.toFinset.card=20 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (squarefree_twenty K)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,degree_twenty]
  let e := (Finset.equivFinOfCardEq h).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i =>
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)⟩

end SP03.Triple.FourSplit.FlowOrbit.Asymmetric

