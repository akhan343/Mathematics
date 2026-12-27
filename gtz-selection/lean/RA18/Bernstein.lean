module
public import RA18.BernsteinCore
public import RA18.Poly
@[expose] public section
/-! Exact integer coefficients and a subdivision proof.
Regenerate with `python3 gtz-selection/experiments/bernstein.py --write`.
The kernel verifies positivity and the identity with the original polynomial. -/

noncomputable section
namespace RA18.Adapt
open RA18.Bern

private def C0 : Grid :=
  ![![28857449920000000, 154984960020000000, 277462215030000000, 186425360500000000],
    ![108397932640000000, 348208535010000000, 380953840170000000, 612923096500000000],
    ![128345517600000000, -220154183370000000, -1247890290660000000, 727693386000000000],
    ![108303354880000000, -327047703360000000, -1214741005800000000, 1199801050000000000],
    ![59498320000000000, 86330055000000000, 136640910000000000, 898605400000000000]]

private def C1 : Grid :=
  ![![150434072103900000, 810224302822200000, 1458402207255225000, 994839890789550000],
    ![537718783390050000, 1703007107517375000, 1891773299872575000, 3285789062244150000],
    ![561746993069700000, -1561893779388375000, -6829310011180500000, 4022714457724500000],
    ![449307013928700000, -2091805164507150000, -6481910033113500000, 6622968935730000000],
    ![276349693341000000, 369454698108000000, 789422744160000000, 4894777005600000000]]

private def C2 : Grid :=
  ![![314813030617680000, 1702626758491653000, 3081925352394409500, 2130230754088224000],
    ![1075807833511758000, 3400827881924533500, 3905097264508887000, 7112888678816929500],
    ![978501473672652000, -3894381332774073000, -14497113306101548500, 9048629700342630000],
    ![726614340707949000, -4947187368876138000, -13428668008407240000, 14736896231280450000],
    ![515288389875090000, 672190142994720000, 1926665161299450000, 10685358071439000000]]

private def C3 : Grid :=
  ![![330665267658687800, 1797880438343404500, 3272549680466461500, 2287280458825110500],
    ![1086942845949258800, 3476582067217227000, 4190734095153164475, 7761784805315096600],
    ![852578066446095450, -4491255177277954425, -14958580128550917300, 10304918778231962850],
    ![570727187902293500, -5541089260799127900, -13509468422449875525, 16487393354252968250],
    ![483939092408814050, 669753041154762525, 2420529934405836750, 11678839632989015000]]

private def C4 : Grid :=
  ![![174353699675546760, 953912068059220200, 1745699839909369740, 1231134360069565200],
    ![555432634955300070, 1822031736060404385, 2328978298448288880, 4263641724536131215],
    ![375086785760574975, -2445430827338268660, -7502649964903411155, 5916733281658432530],
    ![217469964097495380, -2971979351506471275, -6586068572430336990, 9257295982696265415],
    ![229964583887018715, 369290082571895070, 1535790317678785305, 6387784063702622400]]

private def C5 : Grid :=
  ![![36924943973648976, 203419355974298748, 374135830181122788, 265670228566138716],
    ![114977360554868736, 391480744621694283, 532523774462794803, 941880221080933581],
    ![67609862740729827, -506813951146117329, -1459759986263647449, 1365424277267897982],
    ![32354396031729150, -613317183904496565, -1238096316542366655, 2083631912171025435],
    ![44462786230384083, 88603375958120799, 389144545066666809, 1398131174770696818]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private lemma root_identity (x y w : ℝ) :
    1250000000000000000 * poly (0.2+0.031*x) (0.03+0.27*y) (0.03+0.27*w) =
      B5 x (eval C0 y w) (eval C1 y w) (eval C2 y w)
           (eval C3 y w) (eval C4 y w) (eval C5 y w) := by
  simp [poly,B5,eval,row,B4,B3,C0,C1,C2,C3,C4,C5]
  ring

private theorem sufficient (A : Grid)
    (h0 : ∀ i j, 0 < (leftX (leftY (leftX A))) i j)
    (h1 : ∀ i j, 0 < (leftY (rightX (leftY (leftX A)))) i j)
    (h2 : ∀ i j, 0 < (rightY (rightX (leftY (leftX A)))) i j)
    (h3 : ∀ i j, 0 < (rightY (leftX A)) i j)
    (h4 : ∀ i j, 0 < (leftX (leftY (leftX (leftY (rightX A))))) i j)
    (h5 : ∀ i j, 0 < (rightX (leftY (leftX (leftY (rightX A))))) i j)
    (h6 : ∀ i j, 0 < (leftY (leftX (rightY (leftX (leftY (rightX A)))))) i j)
    (h7 : ∀ i j, 0 < (rightY (leftX (rightY (leftX (leftY (rightX A)))))) i j)
    (h8 : ∀ i j, 0 < (rightX (rightY (leftX (leftY (rightX A))))) i j)
    (h9 : ∀ i j, 0 < (leftY (rightX (leftY (rightX A)))) i j)
    (h10 : ∀ i j, 0 < (rightY (rightX (leftY (rightX A)))) i j)
    (h11 : ∀ i j, 0 < (rightY (rightX A)) i j) : Good A :=
  (goodX _
    (goodY _
      (goodX _
        (good_of_pos _ h0)
        (goodY _
          (good_of_pos _ h1)
          (good_of_pos _ h2)))
      (good_of_pos _ h3))
    (goodY _
      (goodX _
        (goodY _
          (goodX _
            (good_of_pos _ h4)
            (good_of_pos _ h5))
          (goodX _
            (goodY _
              (good_of_pos _ h6)
              (good_of_pos _ h7))
            (good_of_pos _ h8)))
        (goodY _
          (good_of_pos _ h9)
          (good_of_pos _ h10)))
      (good_of_pos _ h11)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private lemma good0 : Good C0 := by
  apply sufficient
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private lemma good1 : Good C1 := by
  apply sufficient
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private lemma good2 : Good C2 := by
  apply sufficient
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private lemma good3 : Good C3 := by
  apply sufficient
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private lemma good4 : Good C4 := by
  apply sufficient
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private lemma good5 : Good C5 := by
  apply sufficient
  all_goals decide +kernel

theorem poly_pos (z t l : ℝ) (hz : 0.2 ≤ z) (hu : z ≤ 0.231)
    (ht : 0.03 ≤ t) (hv : t ≤ 0.3) (hl : 0.03 ≤ l) (hk : l ≤ 0.3) : 0 < poly z t l := by
  let x := (z-0.2)/0.031
  let y := (t-0.03)/0.27
  let w := (l-0.03)/0.27
  have hx : 0 ≤ x ∧ x ≤ 1 := by
    unfold x
    have h : (0:ℝ) < 0.031 := by norm_num
    rw [le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith
  have hy : 0 ≤ y ∧ y ≤ 1 := by
    unfold y
    have h : (0:ℝ) < 0.27 := by norm_num
    rw [le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith
  have hw : 0 ≤ w ∧ w ≤ 1 := by
    unfold w
    have h : (0:ℝ) < 0.27 := by norm_num
    rw [le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith
  have h := B5_pos hx.1 hx.2
    (good0 y w hy.1 hy.2 hw.1 hw.2) (good1 y w hy.1 hy.2 hw.1 hw.2)
    (good2 y w hy.1 hy.2 hw.1 hw.2) (good3 y w hy.1 hy.2 hw.1 hw.2)
    (good4 y w hy.1 hy.2 hw.1 hw.2) (good5 y w hy.1 hy.2 hw.1 hw.2)
  rw [←root_identity,show 0.2+0.031*x = z by unfold x; ring,
    show 0.03+0.27*y = t by unfold y; ring,show 0.03+0.27*w = l by unfold w; ring] at h
  exact pos_of_mul_pos_right h (by norm_num)

#print axioms poly_pos
end RA18.Adapt
