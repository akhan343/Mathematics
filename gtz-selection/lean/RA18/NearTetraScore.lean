module
public import RA18.NearTetraCore
@[expose] public section

/-!
The fourth row. A scalar estimate avoids an angular discretization or
interval subdivision of the possible coefficient triples.
-/
noncomputable section
namespace RA18.NearTetra
set_option maxHeartbeats 1200000
set_option linter.style.longLine false

variable {d x y z p q r a b c s t u v : ℝ}

lemma initial_band (hd : Tiny d) (hx : x=1/3+d)
    (hy : y ≤ x) (hz : z ≤ y) (ha : 1-4*d^2 < x+y+z) :
    Band d x ∧ Band d y ∧ Band d z := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hd.sq,hd.pos,hx,hy,hz,ha]

lemma coefficient_error (hd : Tiny d) (hy : Band d y) (hz : Band d z)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) (he : p = a-z*b-y*c) :
    |p - (4*a-(a+b+c))/3| ≤ 202/100000 := by
  have aux {f j : ℝ} (hf : Band d f) (hj : |j| ≤ 1) :
      |(f-1/3)*j| ≤ 101/100000 := by
    rw [abs_mul]
    exact (mul_le_mul (hf.radius) hj (abs_nonneg _) (by linarith only [hd.pos])).trans
      (by linarith only [hd.small])
  rw [show p - (4*a-(a+b+c))/3 = -((z-1/3)*b+(y-1/3)*c) by rw [he]; ring,abs_neg]
  exact (abs_add_le _ _).trans (by linarith only [aux hz hb,aux hy hc])

lemma fourth_norm (ha : |p| ≤ 1) (hb : |q| ≤ 1) (hc : |r| ≤ 1)
    (h1 : |p-(4*a-s)/3| ≤ 202/100000) (h2 : |q-(4*b-s)/3| ≤ 202/100000)
    (h3 : |r-(4*c-s)/3| ≤ 202/100000) (hs : s=a+b+c)
    (he : a*p+b*q+c*r=1) (hl : 19/10 < s) (hu : s ≤ 3) :
    |p+q+r-s/3| ≤ 606/100000 ∧
    |p^2+q^2+r^2+(p+q+r)^2-4/3| ≤ 13/1000 := by
  have h : |p+q+r-s/3| ≤ 606/100000 := by
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  have ht : |p+q+r| ≤ 1007/1000 := by
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have aux {f j : ℝ} (hf : |f| ≤ 1) (hj : |f-(4*j-s)/3| ≤ 202/100000) :
      |f*(f-(4*j-s)/3)| ≤ 202/100000 := by
    rw [abs_mul]
    exact (mul_le_mul hf hj (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h4 : |(p+q+r)*(p+q+r-s/3)| ≤ 1007/1000*(606/100000) := by
    rw [abs_mul]
    exact mul_le_mul ht h (abs_nonneg _) (by norm_num)
  refine ⟨h,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (aux ha h1),abs_le.mp (aux hb h2),
    abs_le.mp (aux hc h3),abs_le.mp h4,he]

lemma max_score (hd : Tiny d) (hx : Band d x)
    (hq : |q| ≤ 1) (hr : |r| ≤ 1) (hf : 4/9 ≤ F (-x) q r)
    (hn : |p^2+q^2+r^2+(p+q+r)^2-4/3| ≤ 13/1000) :
    (p+q+r)*p ≤ 345/1000 := by
  have hm : |3*(x-1/3)*q*r| ≤ 31/10000 := by
    rw [abs_mul,abs_mul,abs_mul]
    have h : |(3:ℝ)| * |x-1/3| ≤ 31/10000 := by
      rw [abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith only [hx.radius,hd.small]
    exact (mul_le_mul ((mul_le_mul h hq (abs_nonneg _) (by norm_num)).trans
      (by norm_num : (31:ℝ)/10000*1 ≤ 31/10000)) hr
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hx' := hx.bounds hd
  have hu := pow_le_pow_left₀ (show 0 ≤ x by linarith only [hx'.1]) hx'.2.1 2
  unfold F at hf
  linarith only [hf,hu,(abs_le.mp hm).2,(abs_le.mp hn).2]

lemma score_lower (hl : 627/1000 ≤ p+q+r)
    (hp : (p+q+r)*p ≤ 345/1000)
    (hq : (p+q+r)*q ≤ 345/1000)
    (hr : (p+q+r)*r ≤ 345/1000)
    (hn : |p^2+q^2+r^2+(p+q+r)^2-4/3| ≤ 13/1000) :
    98/100 < p+q+r := by
  by_contra! hu
  have h0 : 0 ≤ p+q+r := by linarith
  have h1 : 39/100 ≤ (p+q+r)^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 627/1000) hl 2]
  have h2 : (p+q+r)^2 ≤ 97/100 := by
    linarith only [pow_le_pow_left₀ h0 hu 2]
  have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have h4 := mul_le_mul_of_nonneg_right (abs_le.mp hn).1 (sq_nonneg (p+q+r))
  linarith only [h2,h3,h4,
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq),
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hr)]

/-- The high-score row must be close to the negative sum of the basis.
The proof uses the three pair tests directly. -/
theorem fourth_row (hd : Tiny d) (hx : Band d x) (hy : Band d y) (hz : Band d z)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1)
    (h1 : p = a-z*b-y*c) (h2 : q=b-x*c-z*a) (h3 : r=c-y*a-x*b)
    (he : a*p+b*q+c*r=1) (hl : 19/10 < a+b+c)
    (hf : 4/9 ≤ F (-x) q r) (hg : 4/9 ≤ F (-y) r p) (hh : 4/9 ≤ F (-z) p q) :
    9/10 < a ∧ 9/10 < b ∧ 9/10 < c := by
  have ha' := (abs_le.mp ha).2
  have hb' := (abs_le.mp hb).2
  have hc' := (abs_le.mp hc).2
  have e1 := coefficient_error hd hy hz hb hc h1
  have e2 := coefficient_error hd hz hx hc ha h2
  have e3 := coefficient_error hd hx hy ha hb h3
  rw [show b+c+a = a+b+c by ring] at e2
  rw [show c+a+b = a+b+c by ring] at e3
  obtain ⟨hs,hn⟩ := fourth_norm hp hq hr e1 e2 e3 rfl he hl (by linarith)
  have e4 := max_score hd hx hq hr hf hn
  have e5 := max_score (p:=q) hd hy hr hp hg (by
    rw [show q+r+p=p+q+r by ring,show q^2+r^2+p^2=p^2+q^2+r^2 by ring]; exact hn)
  have e6 := max_score (p:=r) hd hz hp hq hh (by
    rw [show r+p+q=p+q+r by ring,show r^2+p^2+q^2=p^2+q^2+r^2 by ring]; exact hn)
  rw [show q+r+p=p+q+r by ring] at e5
  rw [show r+p+q=p+q+r by ring] at e6
  have e7 := score_lower (by linarith only [(abs_le.mp hs).1,hl]) e4 e5 e6 hn
  refine ⟨?_,?_,?_⟩ <;> linarith only [(abs_le.mp hs).2,e7,ha',hb',hc']


lemma row_correction (hd : Tiny d) (hy : Band d y) (hz : Band d z)
    (ha : 9/10 < a) (hb : b ≤ 1) (hc : c ≤ 1)
    (h1 : p = a-z*b-y*c) : 56/100 ≤ 1-y-z+p := by
  obtain ⟨hy',hy'',_⟩ := hy.bounds hd
  obtain ⟨hz',hz'',_⟩ := hz.bounds hd
  linarith only [h1,ha,hy'',hz'',mul_le_mul_of_nonneg_left hb
    (show 0 ≤ z by linarith),mul_le_mul_of_nonneg_left hc (show 0 ≤ y by linarith)]

lemma alpha_bounds (hd : Tiny d) (hx : Band d x) (hy : Band d y) (hz : Band d z)
    (ha : 9/10 < a) (hb : 9/10 < b) (hc : 9/10 < c)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc' : c ≤ 1)
    (h1 : p = a-z*b-y*c) (h2 : q=b-x*c-z*a) (h3 : r=c-y*a-x*b)
    (he : a*p+b*q+c*r=1) (hl : 1-4*d^2 < x+y+z) :
    x+y+z ≤ 1 ∧ 3-(a+b+c) ≤ 15*d^2 := by
  have h1' := mul_le_mul_of_nonneg_right (row_correction hd hy hz ha hb' hc' h1) (sub_nonneg.mpr ha')
  have h2' := mul_le_mul_of_nonneg_right (row_correction hd hz hx hb hc' ha' h2) (sub_nonneg.mpr hb')
  have h3' := mul_le_mul_of_nonneg_right (row_correction hd hx hy hc ha' hb' h3) (sub_nonneg.mpr hc')
  have h4 : (56/100)*(3-(a+b+c)) ≤ 2*(1-(x+y+z)) := by
    linarith only [h1',h2',h3',h1,h2,h3,he]
  constructor <;> linarith only [hl,h4,ha',hb',hc',sq_nonneg d]

lemma corr_close (hd : Tiny d) (hy : Band d y) (hz : Band d z)
    (h0 : x+y+z ≤ 1) (hl : 1-4*d^2 < x+y+z)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hm : 3-(a+b+c) ≤ 15*d^2)
    (h1 : p = a-z*b-y*c) : |p-x| ≤ 19*d^2 := by
  obtain ⟨hy',hy'',_⟩ := hy.bounds hd
  obtain ⟨hz',hz'',_⟩ := hz.bounds hd
  have h2 := mul_le_mul_of_nonneg_right hy' (sub_nonneg.mpr hc)
  have h3 := mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hb)
  have h4 := mul_le_mul_of_nonneg_right hy'' (sub_nonneg.mpr hc)
  have h5 := mul_le_mul_of_nonneg_right hz'' (sub_nonneg.mpr hb)
  rw [abs_le]
  constructor <;> linarith only [h0,hl,ha,hb,hc,hm,h1,h2,h3,h4,h5,sq_nonneg d]

lemma test_close (hd : Tiny d) (hx : Band d x)
    (ht : |t| ≤ 1) (hu : |u| ≤ 1) (hv : |u-v| ≤ 15*d^2)
    (hp : |p-x| ≤ 19*d^2) (hf : 4/9 ≤ F (-p) t u) :
    4/9-130*d^2 ≤ F (-x) t v := by
  have hp' : |p+x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,
      (hx.bounds hd).1,(hx.bounds hd).2.1,hd.sq,hd.small]
  have htu : |3*t*u| ≤ 3 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hu
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 : |(p+x)+3*t*u| ≤ 4 := by
    exact (abs_add_le _ _).trans (by linarith)
  have hxt : |3*x*t| ≤ 11/10 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_nonneg (show 0 ≤ x by linarith only [(hx.bounds hd).1])]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hx.bounds hd).2.1 (by norm_num)) ht
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have huv : |u+v| ≤ 21/10 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,abs_le.mp hv,hd.sq,hd.small]
  have h2 : |(u+v)+3*x*t| ≤ 7/2 := by
    exact (abs_add_le _ _).trans (by linarith)
  have he := mul_le_mul hp h1 (abs_nonneg _) (by positivity)
  have he' := mul_le_mul hv h2 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at he he'
  unfold F at hf ⊢
  linarith only [hf,(abs_le.mp he).2,(abs_le.mp he').2,sq_nonneg d]


lemma pair_test (hd : Tiny d) (hx : Band d x)
    (ht : |t| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hm : 3-(a+b+c) ≤ 15*d^2)
    (hp : |p-x| ≤ 19*d^2) (hs : |s| ≤ 1) (he : s= -(a*t+b*u+c*v))
    (hf : 4/9 ≤ F (-x) u v) (hg : 4/9 ≤ F (-p) t s) :
    Test d x |(u+v)/2| |(v+t)/2| |(t+u)/2| := by
  have bound {f j : ℝ} (h : f ≤ 1) (h' : |j| ≤ 1) : |(1-f)*j| ≤ 1-f := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr h) h'
  have h1 : |s-(-(t+u+v))| ≤ 15*d^2 := by
    rw [he,show -(a*t+b*u+c*v)-(-(t+u+v))=(1-a)*t+(1-b)*u+(1-c)*v by ring]
    apply (abs_add_le _ _).trans
    linarith only [abs_add_le ((1-a)*t) ((1-b)*u),bound ha ht,bound hb hu,bound hc hv,hm]
  have h2 := test_close hd hx ht hs h1 hp hg
  unfold F at h2 hf
  have h3 : (|(v+t)/2|-|(t+u)/2|)^2 = ((v+t)/2-(t+u)/2)^2 ∨
      (|(v+t)/2|-|(t+u)/2|)^2 = ((v+t)/2+(t+u)/2)^2 := by
    rcases le_total 0 ((v+t)/2) with a1|a1 <;> rcases le_total 0 ((t+u)/2) with a2|a2
    · rw [abs_of_nonneg a1,abs_of_nonneg a2]; exact Or.inl rfl
    · rw [abs_of_nonneg a1,abs_of_nonpos a2]; right; ring
    · rw [abs_of_nonpos a1,abs_of_nonneg a2]; right; ring
    · rw [abs_of_nonpos a1,abs_of_nonpos a2]; left; ring
  unfold Test
  rw [sq_abs]
  rcases h3 with h3|h3 <;> rw [h3] <;> linarith only [hf,h2,sq_nonneg d]

/-- Scalar geometry of a candidate fourth direction and a row with a
large projection on the first half-sum. -/
theorem fourth_conflict (hy : y ≤ x) (hz : |z| ≤ y) (hc0 : x ≤ 1/3+1/2000)
    (hx0 : 1/3 < x) (hf0 : 4/9 ≤ F (-x) (-y) (-z))
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1)
    (h1 : p = a-z*b-y*c) (h2 : q=b-x*c-z*a) (h3 : r=c-y*a-x*b)
    (he : a*p+b*q+c*r=1) (hl : 19/10 < a+b+c)
    (hf : 4/9 ≤ F (-x) q r) (hg : 4/9 ≤ F (-y) r p) (hh : 4/9 ≤ F (-z) p q)
    (ht : |t| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hs : |s| ≤ 1) (hs' : s= -(a*t+b*u+c*v))
    (h4 : 4/9 ≤ F (-x) u v) (h5 : 4/9 ≤ F (-y) v t) (h6 : 4/9 ≤ F (-z) t u)
    (h7 : 4/9 ≤ F (-p) t s) (h8 : 4/9 ≤ F (-q) u s) (h9 : 4/9 ≤ F (-r) v s)
    (ht0 : U x/3 ≤ ((u+v)/2)^2)
    (hn : ((u+v)/2)^2/U x + ((v+t)/2)^2/U y + ((t+u)/2)^2/U z ≤ 1+7*(x-1/3)^2) :
    False := by
  obtain ⟨hd,_,hl'⟩ := cone_entry hy hz hc0 hx0 hf0
  have hy' := (le_abs_self _).trans hz
  obtain ⟨bx,by',bz⟩ := initial_band hd (by ring : x=1/3+(x-1/3)) hy hy' hl'
  obtain ⟨fa,fb,fc⟩ := fourth_row hd bx by' bz ha hb hc hp hq hr h1 h2 h3 he hl hf hg hh
  have ha' := (abs_le.mp ha).2
  have hb' := (abs_le.mp hb).2
  have hc' := (abs_le.mp hc).2
  obtain ⟨h0,hm⟩ := alpha_bounds hd bx by' bz fa fb fc ha' hb' hc' h1 h2 h3 he hl'
  have hcone : Cone (x-1/3) x y z := ⟨hd,by ring,⟨hy',hy⟩,h0,hl'⟩
  have g1 := corr_close hd by' bz h0 hl' ha' hb' hc' hm h1
  have g2 := corr_close (x:=y) hd bz bx (by linarith only [h0]) (by linarith only [hl'])
    hb' hc' ha' (by linarith only [hm]) h2
  have g3 := corr_close (x:=z) hd bx by' (by linarith only [h0]) (by linarith only [hl'])
    hc' ha' hb' (by linarith only [hm]) h3
  have e1 := pair_test hd bx ht hu hv ha' hb' hc' hm g1 hs hs' h4 h7
  have e2 := pair_test hd by' hu hv ht hb' hc' ha' (by linarith only [hm]) g2 hs
    (by linarith only [hs']) h5 h8
  have e3 := pair_test hd bz hv ht hu hc' ha' hb' (by linarith only [hm]) g3 hs
    (by linarith only [hs']) h6 h9
  exact scalar_conflict hcone (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (by rw [sq_abs]; exact ht0) (by simp only [sq_abs]; exact hn) e1 e2 e3

#print axioms fourth_row
#print axioms fourth_conflict
end RA18.NearTetra
