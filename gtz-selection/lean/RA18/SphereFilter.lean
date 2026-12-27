module
public import RA18.SphereSharp
@[expose] public section

/-! Additional algebraic root screening, independent of the supplied subdivision trees. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

namespace Fixed

def edge (i : ℤ) := [i,i+1]

def cornerOK (i j k : ℤ) := decide (4*32768 ≤ 9*32*(i*i+j*j+k*k)+27*i*j*k)

def front (i j k : ℤ) :=
  decide (12*1024*1024 ≤ 25*(1024-i*i)*(1024-j*j) ∧
    (0 ≤ k ∨ -(17*32768) ≤ 225*i*j*(k+1))) &&
  (edge i).any (fun a => (edge j).any (fun b => (edge k).any (fun c => cornerOK a b c)))

def shortlist := survivors.filter (fun a => front a.1 a.2.1 a.2.2)

def edgeF (x y z : ℝ) := 32*(x^2+y^2+z^2)+3*x*y*z

variable {x y z : ℝ} {i j k : ℤ}

lemma edge_le (h : (i:ℝ) ≤ x) (g : x ≤ i+1) (y z : ℝ) :
    ∃ a ∈ edge i, edgeF x y z ≤ edgeF a y z := by
  rcases le_total 0 (32*((i:ℝ)+1+x)+3*y*z) with hb|hb
  · refine ⟨i+1,by simp [edge],?_⟩
    unfold edgeF
    push_cast
    linarith only [mul_nonneg hb (sub_nonneg.mpr g)]
  refine ⟨i,by simp [edge],?_⟩
  unfold edgeF
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (show 32*((i:ℝ)+x)+3*y*z ≤ 0 by linarith only [hb]) (sub_nonneg.mpr h)]

lemma edge_rot (x y z : ℝ) : edgeF x y z=edgeF y z x := by unfold edgeF; ring

lemma corners (hb : InBox i j k x y z) (hh : Domain x y z) :
    ∃ a ∈ edge i, ∃ b ∈ edge j, ∃ c ∈ edge k, cornerOK a b c=true := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hb
  obtain ⟨a,ha,ea⟩ := edge_le h1 h2 (32*y) (32*z)
  obtain ⟨b,hb,eb⟩ := edge_le h3 h4 (32*z) a
  obtain ⟨c,hc,ec⟩ := edge_le h5 h6 a b
  rw [edge_rot a (32*y)] at ea
  rw [edge_rot b (32*z)] at eb
  rw [edge_rot c a] at ec
  refine ⟨a,ha,b,hb,c,hc,decide_eq_true ?_⟩
  unfold edgeF at ea eb ec
  exact_mod_cast (show (4:ℝ)*32768 ≤ 9*32*((a:ℝ)*a+(b:ℝ)*b+(c:ℝ)*c)+27*a*b*c by
    linarith only [ea,eb,ec,hh.fail])

lemma determinant_screen (hi : Initial i j k) (hb : InBox i j k x y z) (hh : Domain x y z) :
    12*1024*1024 ≤ 25*(1024-i*i)*(1024-j*j) := by
  have hx : (0:ℝ) ≤ i := by exact_mod_cast (show 0 ≤ i by linarith only [hi.1])
  have hy : (0:ℝ) ≤ j := by exact_mod_cast hi.2.2.1
  have hx' : (i:ℝ) ≤ 23 := by exact_mod_cast hi.2.1
  have hy' : (0:ℝ) ≤ y := (abs_nonneg z).trans hh.third
  have hi' := pow_le_pow_left₀ hx hb.1 2
  have hj' := pow_le_pow_left₀ hy hb.2.2.1 2
  have hu : 0 ≤ 1024-(32*y)^2 := by
    have he := pow_le_pow_left₀ hy' (hh.order.trans hh.bound.le) 2
    linarith only [he]
  have hv : 0 ≤ 1024-(i:ℝ)^2 := by linarith only [pow_le_pow_left₀ hx hx' 2]
  have hm := mul_le_mul (sub_le_sub_left hi' 1024) (sub_le_sub_left hj' 1024) hu hv
  have hd := hh.lo
  unfold D at hd
  exact_mod_cast (show (12:ℝ)*1024*1024 ≤ 25*(1024-(i:ℝ)*i)*(1024-(j:ℝ)*j) by
    linarith only [hm,hd,sq_nonneg (z+x*y)])

lemma product_screen (hi : Initial i j k) (hb : InBox i j k x y z) (hh : Domain x y z)
    (hk : k < 0) : -(17*32768) ≤ 225*i*j*(k+1) := by
  have hx : (0:ℝ) ≤ i := by exact_mod_cast (show 0 ≤ i by linarith only [hi.1])
  have hy : (0:ℝ) ≤ j := by exact_mod_cast hi.2.2.1
  have hz : (k:ℝ)+1 ≤ 0 := by exact_mod_cast (show k+1 ≤ 0 by omega)
  have he := mul_le_mul hb.1 hb.2.2.1 hy (hx.trans hb.1)
  have hp := mul_le_mul_of_nonpos_right he hz
  have hu := mul_le_mul_of_nonneg_left hb.2.2.2.2.2 (mul_nonneg (hx.trans hb.1) (hy.trans hb.2.2.1))
  have hd := hh.lo
  unfold D at hd
  exact_mod_cast (show -(17*32768:ℝ) ≤ 225*i*j*((k:ℝ)+1) by
    linarith only [hd,hh.fail,hp,hu])

theorem front_ok (hi : Initial i j k) (hb : InBox i j k x y z) (hh : Domain x y z) :
    front i j k=true := by
  simp only [front,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  refine ⟨⟨determinant_screen hi hb hh,?_⟩,corners hb hh⟩
  exact or_iff_not_imp_left.mpr fun hk => product_screen hi hb hh (lt_of_not_ge hk)

def ShortReplay := ∀ a ∈ shortlist, ∃ p, check (gridI a.1 a.2.1 a.2.2) initial p=true

theorem short_cover (h : ShortReplay) : Cover := by
  intro i j k hi x y z hb hd
  have hl : (i,j,k) ∈ shortlist :=
    List.mem_filter.mpr ⟨survives_root hi hb hd,front_ok hi hb hd⟩
  obtain ⟨p,hp⟩ := h _ hl
  have he : checkRoot i j k p=true := by
    rw [checkRoot,initial_ok,Bool.true_and]
    exact hp
  by_cases h3 : Separated x y z none (First x y z)
  · exact Or.inl h3
  right
  intro v hv
  obtain ⟨u,w,hr⟩ := roots hv.nonzero
  exact ((root_sound he u w).sound hb.grid_has hd hr hv).resolve_left h3

theorem of_short (h : ShortReplay) : Statement := of_cover (short_cover h)

theorem short_equality {ι : Type} [Fintype ι] (h : ShortReplay) (A : Frame ι 3) (d : ι → ℝ)
    (hu : ∀ i, A i ⬝ᵥ A i=1) (hn : ∀ i, 0 ≤ d i) (hi : Volume.isotropic A d) :
    ¬StrictWinner A ↔ Configuration A d :=
  ⟨configuration_of_no_strict (weak_of_cover (short_cover h)) hu ⟨hn,total hu hi,hi⟩,
    configuration_no_strict hu⟩

theorem short_bound {n r : ℕ} (h : ShortReplay) (hr : 1 ≤ r) (hn : r < n)
    (hk : min r (n-r)=3) (U : Frame (Fin n) r) (ho : ortho U) (he : EqualLength U) :
    ∃ e : Fin r ↪ Fin n, inverseBound n (rows U e) := by
  apply selected_floor.mp
  rcases show r=3 ∨ n=r+3 by omega with h3|h3
  · subst r
    exact rank_three (of_short h) (by omega) ho he
  exact corank_three (of_short h) h3 ho he

theorem short_three {n : ℕ} (h : ShortReplay) (hn : 0 < n) (V : Frame (Fin n) 3)
    (ho : ortho V) (he : EqualLength V) : ¬Selected true V ↔ Repeated V := by
  rw [strict_directions,← balanced_iff hn]
  exact short_equality h _ _ (he.unit hn) (fun _ => by positivity) (scale_isotropic ho hn)

theorem short_corank {n r : ℕ} (h : ShortReplay) (hn : n=r+3) (U : Frame (Fin n) r)
    (ho : ortho U) (he : EqualLength U) :
    ¬Selected true U ↔ ∃ V : Frame (Fin n) 3, ortho V ∧ Complement U V ∧ Repeated V := by
  constructor
  · obtain ⟨V,hv,hc⟩ := completion hn ho
    intro hs
    refine ⟨V,hv,hc,(short_three h (by omega) V hv (hc.length hn (by omega) he)).mp ?_⟩
    exact fun h1 => hs (hc.transfer hn (by omega) ho h1)
  rintro ⟨V,hv,hc,hr⟩ hs
  have h1 := (short_three h (by omega) V hv (hc.length hn (by omega) he)).mpr hr
  exact h1 (hc.symm.transfer (by omega) (by omega) hv hs)

theorem short_strict {n r : ℕ} (h : ShortReplay) (hr : 1 ≤ r) (hn : r < n)
    (hk : min r (n-r)=3) (U : Frame (Fin n) r) (ho : ortho U) (he : EqualLength U)
    (h4 : ¬4 ∣ n) : Selected true U := by
  by_contra hs
  apply h4
  rcases show r=3 ∨ n=r+3 by omega with h3|h3
  · subst r
    exact ((balanced_iff (by omega)).mpr ((short_three h (by omega) U ho he).mp hs)).divides (by omega)
  obtain ⟨V,_,_,ha⟩ := (short_corank h h3 U ho he).mp hs
  exact ((balanced_iff (by omega)).mpr ha).divides (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem short_count : shortlist.length=830 := by decide +kernel

#print axioms front_ok
#print axioms short_count
#print axioms of_short
#print axioms short_equality
#print axioms short_bound
#print axioms short_three
#print axioms short_corank
#print axioms short_strict

end Fixed
end RA18.Sphere
