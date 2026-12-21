module
public import SP03.FlowOrbitSymmetric
/-! A degree twenty-seven separable polynomial indexing the symmetric orbit labels. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.Symmetric
open Polynomial
variable (K : Type) [Field K]
def selector : K[X] :=
  (C 1*X+C 260)*
  (C 1*X^17+C 9*X^16+C 987*X^15+C 25*X^14+C 128*X^13+C 130*X^12+C 459*X^11+C 691*X^10+C 570*X^9+C 151*X^8+C 692*X^7+C 390*X^6+C 215*X^5+C 44*X^4+C 593*X^3+C 18*X^2+C 905*X+C 386)*
  (C 1*X^3+C 496*X^2+C 20*X+C 154)*
  (C 1*X^6+C 772*X^5+C 742*X^4+C 914*X^3+C 316*X^2+C 46*X+C 422)
set_option maxHeartbeats 25000000
set_option maxRecDepth 4000
theorem degree_twenty_seven : (selector K).natDegree = 27 := by
  unfold selector
  compute_degree!
variable [CharP K 1009]
theorem squarefree_twenty_seven : (selector K).Separable := by
  rw [separable_def]
  refine ⟨818*X^25+818*X^24+369*X^23+865*X^22+304*X^21+572*X^20+561*X^19+488*X^18+433*X^17+134*X^16+239*X^15+209*X^14+18*X^13+325*X^12+819*X^11+786*X^10+140*X^9+609*X^8+912*X^7+644*X^6+403*X^5+448*X^4+436*X^3+21*X^2+502*X+762,
    605*X^26+216*X^25+415*X^24+566*X^23+691*X^22+807*X^21+463*X^20+535*X^19+283*X^18+404*X^17+977*X^16+567*X^15+377*X^14+636*X^13+274*X^12+818*X^11+555*X^10+518*X^9+274*X^8+244*X^7+647*X^6+183*X^5+437*X^4+818*X^3+87*X^2+733*X+910,?_⟩
  have hz : (1009 : K[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K[X] 1009
  let Q : K[X] :=
    17*X^52+25214*X^51+11514259*X^50+1647267970*X^49+
    25560111314*X^48+1409895317909*X^47+1954451289251*X^46+3654327779167*X^45+
    4410015583326*X^44+6279808946641*X^43+9157799823106*X^42+10623013061794*X^41+
    12709174331112*X^40+13797841991578*X^39+15605937068653*X^38+18472725410515*X^37+
    19779813019967*X^36+21342046302860*X^35+21509861976661*X^34+21790432884188*X^33+
    23979182988289*X^32+24003323748279*X^31+25151324988077*X^30+24541281802528*X^29+
    24137934100489*X^28+24674034932875*X^27+23572725199905*X^26+23521951234110*X^25+
    23059195853252*X^24+22243988681436*X^23+23344977440192*X^22+22483117498372*X^21+
    22259709164794*X^20+21122390434562*X^19+18762395663853*X^18+18570323350232*X^17+
    17803469127006*X^16+16057631855279*X^15+14300972359528*X^14+12312954177156*X^13+
    10382166907051*X^12+8738396653795*X^11+7065319199238*X^10+5531329834632*X^9+
    4865251433890*X^8+4090037942092*X^7+3007088190370*X^6+2250729410218*X^5+
    1178545172268*X^4+562071430084*X^3+314928742256*X^2+82368855400*X+
    20144634271
  calc
    _ = 1 + 1009*Q := by
      simp only [selector, derivative_mul,map_add,derivative_C,derivative_X,derivative_pow,Q]
      simp only [map_one,map_ofNat,Nat.cast_ofNat]
      ring
    _ = 1 := by rw [hz,zero_mul,add_zero]

theorem roots_twenty_seven [IsAlgClosed K] :
    ∃ f : Fin 27 → K, Function.Injective f ∧ ∀ i, (selector K).IsRoot (f i) := by
  classical
  have h : (selector K).roots.toFinset.card=27 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (squarefree_twenty_seven K)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,degree_twenty_seven]
  let e := (Finset.equivFinOfCardEq h).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i =>
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)⟩

end SP03.Triple.FourSplit.FlowOrbit.Symmetric

