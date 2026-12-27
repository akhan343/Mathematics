module
public import RA18.Dual
@[expose] public section

/-!
A real two-row selection theorem for positive contractions of trace at most two.
The ambient dimension of a Gram representation is arbitrary.
-/

open Finset Matrix Module
noncomputable section
namespace RA18.Direct
variable {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev V (κ : Type) := κ → ℝ

def energy (s : Finset ι) (v : ι → V κ) (p : ι → ℝ) (x : V κ) :=
  ∑ i ∈ s, p i * (v i ⬝ᵥ x)^2

def weight (s : Finset ι) (v : ι → V κ) (p : ι → ℝ) :=
  ∑ i ∈ s, p i * (v i ⬝ᵥ v i)

structure Bad (c : ℝ) (s : Finset ι) (v : ι → V κ) (p : ι → ℝ) : Prop where
  pos : ∀ i ∈ s, 0 < p i
  total : ∑ i ∈ s, p i = 1
  cost : weight s v p < 2*c
  cap : ∀ x, energy s v p x ≤ c * (x ⬝ᵥ x)
  pair : ∀ i ∈ s, ∀ j ∈ s, 1 ≤ (v i ⬝ᵥ v j)^2

variable {c : ℝ} {s : Finset ι} {v : ι → V κ} {p : ι → ℝ}

omit [Fintype ι] in
lemma Bad.diag (h : Bad c s v p) (hc : c < 1) (i : ι) (hi : i ∈ s) :
    1 < v i ⬝ᵥ v i := by
  have hle : 1 ≤ energy s v p (v i) := by
    calc
    _ = ∑ j ∈ s, p j := h.total.symm
    _ ≤ _ := sum_le_sum fun j hj =>
      le_mul_of_one_le_right (h.pos j hj).le (h.pair j hj i hi)
  have hl := hle.trans (h.cap (v i))
  have hv : 0 < v i ⬝ᵥ v i := by nlinarith [self_nn (v i), h.pair i hi i hi]
  nlinarith [mul_lt_mul_of_pos_right hc hv]

omit [Fintype ι] in
lemma Bad.tight (h : Bad c s v p) (hc : c < 1) (i : ι) (hi : i ∈ s) :
    p i * (v i ⬝ᵥ v i + 1) < 1 := by
  classical
  have hi' := h.diag hc i hi
  have hu := h.cap (v i)
  unfold energy at hu
  rw [← sum_erase_add _ _ hi] at hu
  have hl : (∑ j ∈ s.erase i, p j) ≤ ∑ j ∈ s.erase i, p j * (v j ⬝ᵥ v i)^2 :=
    sum_le_sum fun j hj => le_mul_of_one_le_right (h.pos j (mem_erase.mp hj).2).le
      (h.pair j (mem_erase.mp hj).2 i hi)
  rw [sum_erase_eq_sub hi,h.total] at hl
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hi').le
  nlinarith

omit [Fintype ι] in
lemma Bad.nonempty (h : Bad c s v p) : s.Nonempty := by
  by_contra! hs
  simpa [hs] using h.total

omit [Fintype ι] in
lemma cs (x y : V κ) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ x y

def shrink (y : V κ) (a : ℝ) (x : V κ) := x - (a * (x ⬝ᵥ y)) • y

lemma shrink_dot (x z y : V κ) (a : ℝ) :
    shrink y a x ⬝ᵥ shrink y a z =
      x ⬝ᵥ z - a * (2 - a * (y ⬝ᵥ y)) * ((x ⬝ᵥ y) * (z ⬝ᵥ y)) := by
  simp only [shrink,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm y z]
  ring

lemma shrink_self (x y : V κ) (a : ℝ) (ha : 0 < a) (hay : a * (y ⬝ᵥ y) < 2) :
    shrink y a x ⬝ᵥ shrink y a x ≤ x ⬝ᵥ x := by
  rw [shrink_dot]
  exact sub_le_self _ (mul_nonneg (mul_pos ha (sub_pos.mpr hay)).le (mul_self_nonneg _))

omit [Fintype ι] in
lemma Bad.contract (h : Bad c s v p) (hp : 0 ≤ c) (y : V κ) (a : ℝ)
    (ha : 0 < a) (hay : a * (y ⬝ᵥ y) < 2)
    (ht : ∀ i ∈ s, ∀ j ∈ s, 1 ≤ (shrink y a (v i) ⬝ᵥ shrink y a (v j))^2) :
    Bad c s (fun i => shrink y a (v i)) p := by
  refine ⟨h.pos,h.total,lt_of_le_of_lt ?_ h.cost,fun x => ?_,ht⟩
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (shrink_self _ _ _ ha hay)
      (h.pos i hi).le
  · have eq : ∀ z, shrink y a z ⬝ᵥ x = z ⬝ᵥ shrink y a x := by
      intro z
      simp only [shrink,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,dotProduct_comm y x]
      ring
    simpa only [energy,eq] using (h.cap (shrink y a x)).trans
      (mul_le_mul_of_nonneg_left (shrink_self _ _ _ ha hay) hp)

def Optimal (s : Finset ι) (v : ι → V κ) : Prop :=
  ∀ y : V κ, (∃ i ∈ s, v i ⬝ᵥ y ≠ 0) →
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ (v i ⬝ᵥ v j) * ((v i ⬝ᵥ y) * (v j ⬝ᵥ y)) > 0

omit [Fintype ι] in
lemma get_optimal (h : Bad c s v p) (hp : 0 ≤ c) (hc : c < 1) :
    ∃ w : ι → V κ, Bad c s w p ∧ Optimal s w := by
  let L := fun i (_ : κ) => |v i ⬝ᵥ v i| + 1
  let K := Set.Icc (-L) L ∩ {w : ι → V κ |
    (∀ i, w i ⬝ᵥ w i ≤ v i ⬝ᵥ v i) ∧
    (∀ x, energy s w p x ≤ c * (x ⬝ᵥ x)) ∧
    (∀ i ∈ s, ∀ j ∈ s, 1 ≤ (w i ⬝ᵥ w j)^2)}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le ?_ continuous_const).inter
      ((isClosed_iInter fun x => isClosed_le ?_ continuous_const).inter
       (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
        isClosed_iInter fun _ => isClosed_le continuous_const ?_)) <;>
      simp only [energy,dotProduct] <;> fun_prop
  have box {w : ι → V κ} (hw : ∀ i, w i ⬝ᵥ w i ≤ v i ⬝ᵥ v i) :
      w ∈ Set.Icc (-L) L := by
    have hle (i : ι) (k : κ) : |w i k| ≤ L i k := by
      have hsq : w i k * w i k ≤ w i ⬝ᵥ w i :=
        single_le_sum (f := fun j => w i j * w i j)
          (fun _ _ => mul_self_nonneg _) (mem_univ k)
      unfold L
      nlinarith [hw i,le_abs_self (v i ⬝ᵥ v i),sq_abs (w i k)]
    exact ⟨fun i k => (abs_le.mp (hle i k)).1,fun i k => (abs_le.mp (hle i k)).2⟩
  have hv : v ∈ K := ⟨box (fun _ => le_rfl),fun _ => le_rfl,h.cap,h.pair⟩
  obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn ⟨v,hv⟩
    (f := fun w => weight s w p) (by unfold weight dotProduct; fun_prop)
  have hh : Bad c s w p := ⟨h.pos,h.total,lt_of_le_of_lt (hmin hv) h.cost,hw.2.2.1,hw.2.2.2⟩
  refine ⟨w,hh,?_⟩
  rintro y ⟨i,hi,hiy⟩
  by_contra! han
  have hex : ∀ j ∈ s, ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → b ≤ a →
      1 < shrink y b (w j) ⬝ᵥ shrink y b (w j) := by
    intro j hj
    let D := 1 + 2 * (w j ⬝ᵥ y)^2
    have hd : 0 < D := by unfold D; positivity
    refine ⟨(w j ⬝ᵥ w j - 1)/D,div_pos (sub_pos.mpr (hh.diag hc j hj)) hd,?_⟩
    intro b hb hba
    have he := (le_div_iff₀ hd).mp hba
    rw [shrink_dot]
    unfold D at he
    nlinarith [mul_nonneg (sq_nonneg (b * (w j ⬝ᵥ y))) (self_nn y)]
  choose! f hf hle using hex
  obtain ⟨j,hj,hj'⟩ := exists_min_image s f h.nonempty
  let a := min (f j) (1 / (y ⬝ᵥ y + 1))
  have ha : 0 < a := lt_min (hf j hj) (by have := self_nn y; positivity)
  have hay : a * (y ⬝ᵥ y) < 2 := by
    have ht : a ≤ 1 / (y ⬝ᵥ y + 1) := min_le_right _ _
    linarith [(le_div_iff₀ (by linarith [self_nn y] : 0 < y ⬝ᵥ y + 1)).mp ht]
  have ht : ∀ k ∈ s, ∀ l ∈ s, 1 ≤ (shrink y a (w k) ⬝ᵥ shrink y a (w l))^2 := by
    intro k hk l hl
    by_cases e : k = l
    · subst l
      nlinarith [hle k hk a ha ((min_le_left _ _).trans (hj' k hk))]
    rw [shrink_dot]
    have hn := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha (sub_pos.mpr hay)).le (han k hk l hl e)
    nlinarith [hh.pair k hk l hl,sq_nonneg (a*(2-a*(y ⬝ᵥ y))*((w k ⬝ᵥ y)*(w l ⬝ᵥ y)))]
  have hs := hh.contract hp y a ha hay ht
  have hs' : (fun k => shrink y a (w k)) ∈ K := by
    have he k : w k ⬝ᵥ w k ≤ v k ⬝ᵥ v k := hw.2.1 k
    exact ⟨box (fun k => (shrink_self _ _ _ ha hay).trans (he k)),
      fun k => (shrink_self _ _ _ ha hay).trans (he k),hs.cap,ht⟩
  apply (not_lt_of_ge (hmin hs'))
  apply sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (shrink_self _ _ _ ha hay)
    (h.pos k hk).le)
  refine ⟨i,hi,mul_lt_mul_of_pos_left ?_ (h.pos i hi)⟩
  rw [shrink_dot]
  exact sub_lt_self _ (mul_pos (mul_pos ha (sub_pos.mpr hay))
    (by simpa [sq] using sq_pos_of_ne_zero hiy))

omit [Fintype ι] in
lemma cap_sphere (b : ℝ) (h : ∀ x, x ⬝ᵥ x = 1 → energy s v p x ≤ b)
    (x : V κ) : energy s v p x ≤ b * (x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx,energy]
  have hpos := self_pos hx
  let a := (Real.sqrt (x ⬝ᵥ x))⁻¹
  have he : a^2 * (x ⬝ᵥ x) = 1 := by
    rw [show a = _ from rfl,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  have he' : (a • x) ⬝ᵥ (a • x) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    nlinarith
  have hh := h _ he'
  simp only [energy,dotProduct_smul,smul_eq_mul,mul_pow] at hh
  have ht : a^2 * energy s v p x ≤ b := by
    unfold energy
    rw [mul_sum]
    simpa only [mul_left_comm (a^2)] using hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (show a ≠ 0 from
    inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos)))
  rwa [mul_left_comm,he,mul_one]

omit [Fintype ι] in
lemma saturate (h : Bad c s v p) (hc : c < 1) :
    ∃ q u, Bad c s v q ∧ u ⬝ᵥ u = 1 ∧ energy s v q u = c := by
  classical
  obtain ⟨j,hj,hmin⟩ := exists_min_image s (fun i => v i ⬝ᵥ v i) h.nonempty
  let Q := fun (t : ℝ) (i : ι) => (1-t) * p i + if i = j then t else 0
  have formula (f : ι → ℝ) (t : ℝ) :
      ∑ i ∈ s, Q t i * f i = (1-t)*(∑ i ∈ s, p i * f i)+t*f j := by
    simp only [Q,add_mul,mul_assoc,sum_add_distrib,←mul_sum,ite_mul,zero_mul]
    simp [hj]
  let K := Set.Icc (0:ℝ) 1 ∩ {t | ∀ x, energy s v (Q t) x ≤ c * (x ⬝ᵥ x)}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    unfold energy
    simp_rw [formula]
    fun_prop
  have h0 : (0:ℝ) ∈ K := by
    refine ⟨⟨le_rfl,zero_le_one⟩,fun x => ?_⟩
    simpa [energy,Q] using h.cap x
  obtain ⟨t,ht,hmax⟩ := hK.exists_isMaxOn ⟨0,h0⟩ continuousOn_id
  have ht0 := ht.1.1
  have hgt := h.diag hc j hj
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht.1.2 ?_
    intro he
    have hle := ht.2 (v j)
    unfold energy at hle
    rw [formula,he] at hle
    nlinarith
  have hq : Bad c s v (Q t) := by
    refine ⟨fun i hi => ?_,?_,?_,ht.2,h.pair⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) (h.pos i hi))
        (by split <;> linarith)
    · have e := formula (fun _ => 1) t
      simpa [h.total] using e
    · have hle : v j ⬝ᵥ v j ≤ weight s v p := by
        calc
          _ = (∑ i ∈ s, p i) * (v j ⬝ᵥ v j) := by rw [h.total,one_mul]
          _ ≤ _ := by
            rw [sum_mul]
            exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (h.pos _ hi).le
      unfold weight
      rw [formula]
      unfold weight at hle
      have hcost := h.cost
      unfold weight at hcost
      nlinarith
  let U := {x : V κ | x ⬝ᵥ x = 1}
  have hU : IsCompact U := by
    have eq : U = Set.Icc (-1) 1 ∩ {x : V κ | x ⬝ᵥ x = 1} := by
      ext x
      refine ⟨fun hx => ⟨?_,hx⟩,fun hx => hx.2⟩
      change x ⬝ᵥ x = 1 at hx
      have he k : x k * x k ≤ x ⬝ᵥ x :=
        single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (mem_univ k)
      constructor <;> intro k
      · change -1 ≤ x k
        nlinarith [he k]
      · change x k ≤ 1
        nlinarith [he k]
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
  have hn : U.Nonempty := by
    refine ⟨(Real.sqrt (v j ⬝ᵥ v j))⁻¹ • v j,?_⟩
    change _ ⬝ᵥ _ = 1
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,
      inv_pow,Real.sq_sqrt (self_nn _),inv_mul_cancel₀ (by linarith)]
  obtain ⟨u,hu,hum⟩ := hU.exists_isMaxOn hn (f := energy s v (Q t))
    (by unfold energy dotProduct; fun_prop)
  change u ⬝ᵥ u = 1 at hu
  refine ⟨Q t,u,hq,hu,?_⟩
  have hle := hq.cap u
  rw [hu,mul_one] at hle
  by_contra hne
  let b := energy s v (Q t) u
  have hb : b < c := lt_of_le_of_ne hle hne
  have he : 0 < (v j ⬝ᵥ v j) - b := by linarith
  let a := (c-b) / ((v j ⬝ᵥ v j)-b)
  have ha : 0 < a := div_pos (sub_pos.mpr hb) he
  have ha1 : a < 1 := by rw [div_lt_one he]; linarith
  have ea : (1-a)*b + a*(v j ⬝ᵥ v j) = c := by
    nlinarith [show a * (v j ⬝ᵥ v j - b) = c-b from div_mul_cancel₀ _ he.ne']
  have hf : (1-a)*t+a ∈ K := by
    refine ⟨⟨by nlinarith,by nlinarith⟩,?_⟩
    apply cap_sphere
    intro x hx
    have hm : energy s v (Q t) x ≤ b := hum (show x ∈ U from hx)
    have he' := cs (v j) x
    rw [hx,mul_one] at he'
    unfold energy at hm ⊢
    rw [formula] at hm ⊢
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_pos.mpr ha1).le,
      mul_le_mul_of_nonneg_left he' ha.le]
  have hc' : (1-a)*t+a ≤ t := hmax hf
  nlinarith

def polar (s : Finset ι) (v : ι → V κ) (p : ι → ℝ) (u x : V κ) :=
  ∑ i ∈ s, p i * ((v i ⬝ᵥ u) * (v i ⬝ᵥ x))

omit [Fintype ι] in
lemma energy_add (x u : V κ) (a : ℝ) : energy s v p (x + a • u) =
    energy s v p x + (2*a) * polar s v p u x + a^2 * energy s v p u := by
  simp only [energy,polar,dotProduct_add,dotProduct_smul,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
lemma polar_eigen (h : Bad c s v p) {u : V κ} (hu : u ⬝ᵥ u = 1) (he : energy s v p u = c)
    (x : V κ) : polar s v p u x = c * (u ⬝ᵥ x) := by
  have hall (t : ℝ) :
      0 ≤ (0:ℝ)*(t*t)+ (2*(c*(u ⬝ᵥ x)-polar s v p u x))*t + (c*(x ⬝ᵥ x)-energy s v p x) := by
    have hh := h.cap (x+t • u)
    rw [energy_add,he] at hh
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm x u,hu] at hh
    nlinarith
  have hz := discrim_le_zero hall
  unfold discrim at hz
  nlinarith [sq_nonneg (polar s v p u x - c*(u ⬝ᵥ x))]

omit [Fintype ι] in
lemma cap_of_polar (h : ∀ i ∈ s, 0 ≤ p i) (hc : weight s v p ≤ 2*c)
    {u : V κ} (hu : u ⬝ᵥ u = 1) (he : ∀ x, polar s v p u x = c*(u ⬝ᵥ x)) (x : V κ) :
    energy s v p x ≤ c*(x ⬝ᵥ x) := by
  let z := x - (u ⬝ᵥ x) • u
  have hz : u ⬝ᵥ z = 0 := by simp [z,dotProduct_sub,dotProduct_smul,hu]
  have heu : energy s v p u = c := by simpa [energy,polar,sq,hu] using he u
  have hle (i : ι) : (v i ⬝ᵥ z)^2 ≤ (v i ⬝ᵥ v i - (v i ⬝ᵥ u)^2) * (z ⬝ᵥ z) := by
    have hs := cs (v i - (v i ⬝ᵥ u) • u) z
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hu,hz,dotProduct_comm u (v i)] at hs
    nlinarith
  have hz' : energy s v p z ≤ c * (z ⬝ᵥ z) := by
    calc
    _ ≤ (weight s v p - energy s v p u)*(z ⬝ᵥ z) := by
      simp only [energy,weight,←sum_sub_distrib,sum_mul]
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (hle i) (h _ hi)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (self_nn z)
  have eq : z + (u ⬝ᵥ x) • u = x := sub_add_cancel _ _
  conv_lhs => rw [← eq,energy_add,he,hz,heu]
  have heq : z ⬝ᵥ z = x ⬝ᵥ x - (u ⬝ᵥ x)^2 := by
    simp only [z,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hu,dotProduct_comm x u]
    ring
  rw [heq] at hz'
  nlinarith

def Minimal (c : ℝ) (s : Finset ι) (κ : Type) [Fintype κ] : Prop :=
  ∀ (t : Finset ι) (v : ι → V κ) (p : ι → ℝ), t ⊂ s → Bad c t v p → False

omit [Fintype ι] in
lemma force (h : Bad c s v p) (hm : Minimal c s κ) {u : V κ} (hu : u ⬝ᵥ u = 1)
    (he : energy s v p u = c) (f : ι → ℝ)
    (hf : ∑ i ∈ s, f i = 0) (hpol : ∀ x, polar s v f u x = 0)
    (hw : 0 ≤ weight s v f) : ∀ i ∈ s, f i = 0 := by
  classical
  by_cases hex : ∃ i ∈ s, 0 < f i
  · obtain ⟨i,hif,hmin⟩ := exists_min_image (s.filter fun i => 0 < f i)
      (fun i => p i / f i) (by simpa [Finset.Nonempty] using hex)
    obtain ⟨hi,hfi⟩ := mem_filter.mp hif
    let z := p i / f i
    have hz : 0 < z := div_pos (h.pos _ hi) hfi
    let q := fun j => p j - z*f j
    let t := s.filter fun i => 0 < q i
    have hq (j) (hj : j ∈ s) : 0 ≤ q j := by
      apply sub_nonneg.mpr
      rcases le_or_gt (f j) 0 with hle | hg
      · exact (mul_nonpos_of_nonneg_of_nonpos hz.le hle).trans (h.pos _ hj).le
      exact (le_div_iff₀ hg).mp (hmin j (mem_filter.mpr ⟨hj,hg⟩))
    have hqi : q i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hfi.ne').symm
    have hs : t ⊂ s := ⟨filter_subset _ _,fun hn => by
      have := (mem_filter.mp (hn hi)).2
      linarith⟩
    have ht (g : ι → ℝ) :
        (∑ i ∈ t, q i * g i) = (∑ i ∈ s, p i * g i) - z * (∑ i ∈ s, f i * g i) := by
      rw [sum_subset hs.1 (by
        intro j hj hn
        have hj' : q j ≤ 0 := not_lt.mp (fun hj' => hn (mem_filter.mpr ⟨hj,hj'⟩))
        rw [le_antisymm hj' (hq _ hj),zero_mul])]
      simp only [q,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
    have hcost : weight t v q < 2*c := by
      unfold weight
      rw [ht]
      exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg hz.le hw)) h.cost
    have hpe : ∀ x, polar t v q u x = c * (u ⬝ᵥ x) := by
      intro x
      unfold polar
      rw [ht,show (∑ i ∈ s, f i * ((v i ⬝ᵥ u) * (v i ⬝ᵥ x))) = 0 from hpol x,mul_zero,sub_zero]
      exact polar_eigen h hu he x
    exact False.elim (hm t v q hs ⟨fun j hj => (mem_filter.mp hj).2,
      by simpa [h.total,hf] using ht (fun _ => 1),hcost,
      cap_of_polar (fun j hj => hq j (hs.1 hj)) hcost.le hu hpe,
      fun j hj k hk => h.pair j (hs.1 hj) k (hs.1 hk)⟩)
  push Not at hex
  exact (sum_eq_zero_iff_of_nonpos hex).mp hf

omit [Fintype ι] in
lemma span_large (h : Bad c s v p) (hm : Minimal c s κ)
    {u : V κ} (hu : u ⬝ᵥ u = 1) (he : energy s v p u = c)
    (W : Submodule ℝ (V κ)) (hw : ∀ i ∈ s, v i ∈ W) :
    s.card ≤ 1 + finrank ℝ W := by
  classical
  let g := fun i => if hi : i ∈ s then
    ((1:ℝ),(v i ⬝ᵥ u) • (⟨v i,hw i hi⟩ : W)) else (0,0)
  have hl : LinearIndepOn ℝ g s := by
    by_contra hn
    obtain ⟨f,hf,i,hi,hne⟩ := not_linearIndepOn_finset_iff.mp hn
    have hfst : ∑ j ∈ s, f j = 0 := by
      have hz := congrArg Prod.fst hf
      rw [Prod.fst_sum] at hz
      refine Eq.trans (sum_congr rfl ?_) hz
      intro j hj
      simp [g,hj]
    have hpol (x : V κ) : polar s v f u x = 0 := by
      have hz := congrArg Prod.snd hf
      rw [Prod.snd_sum] at hz
      have hs := congrArg (fun z : W => (z.val ⬝ᵥ x)) hz
      simp only [Submodule.coe_sum,sum_dotProduct,Prod.snd_zero,Submodule.coe_zero,
        zero_dotProduct] at hs
      refine Eq.trans (sum_congr rfl ?_) hs
      intro j hj
      simp [g,hj,smul_dotProduct]
    rcases le_total 0 (weight s v f) with hh|hh
    · exact hne (force h hm hu he f hfst hpol hh i hi)
    · have hh' : 0 ≤ weight s v (-f) := by simpa [weight,neg_mul] using neg_nonneg.mpr hh
      have hf' : ∑ j ∈ s, (-f) j = 0 := by simp [hfst]
      have hpol' (x : V κ) : polar s v (-f) u x = 0 := by
        simpa [polar,neg_mul] using congrArg Neg.neg (hpol x)
      exact (neg_ne_zero.mpr hne) (force h hm hu he (-f) hf' hpol' hh' i hi)
  simpa [finrank_prod] using hl.linearIndependent.fintype_card_le_finrank

lemma dual_vector (f : V κ →ₗ[ℝ] ℝ) : ∃ y : V κ, ∀ z, f z = z ⬝ᵥ y := by
  classical
  refine ⟨fun i => f (Pi.single i 1),fun z => ?_⟩
  have eq : (∑ i, z i • (Pi.single i 1 : V κ)) = z := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [← eq,map_sum]
  simp [dotProduct]

omit [Fintype ι] in
lemma Optimal.sign (ho : Optimal s v) {i j : ι} {y : V κ}
    (hv : ∃ k ∈ s, v k ⬝ᵥ y ≠ 0)
    (hz : ∀ k ∈ s, k ≠ i → k ≠ j → v k ⬝ᵥ y = 0) :
    0 < (v i ⬝ᵥ v j) * ((v i ⬝ᵥ y) * (v j ⬝ᵥ y)) := by
  obtain ⟨k,hk,l,hl,hkl,hp⟩ := ho y hv
  have hk' : k = i ∨ k = j := by
    by_contra! hn
    simp [hz _ hk hn.1 hn.2] at hp
  have hl' : l = i ∨ l = j := by
    by_contra! hn
    simp [hz _ hl hn.1 hn.2] at hp
  rcases hk' with rfl|rfl <;> rcases hl' with rfl|rfl
  · contradiction
  · exact hp
  · rwa [dotProduct_comm (v l) (v k),mul_comm (v l ⬝ᵥ y)]
  · contradiction

omit [Fintype ι] in
lemma pair_probe (ho : Optimal s v)
    (hd : ∀ W : Submodule ℝ (V κ), (∀ k ∈ s, v k ∈ W) → s.card ≤ 1 + finrank ℝ W)
    (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ y : V κ, v i ⬝ᵥ y = 1 ∧ 0 < (v i ⬝ᵥ v j) * (v j ⬝ᵥ y) ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → v k ⬝ᵥ y = 0 := by
  classical
  let t := (s.erase i).erase j
  let W := Submodule.span ℝ (↑(t.image v) : Set (V κ))
  have hdim : finrank ℝ W ≤ t.card := by
    have hh := finrank_span_le_card (R := ℝ) (↑(t.image v) : Set (V κ))
    simpa [W] using hh.trans (by simpa using (card_image_le (s := t) (f := v)))
  have hex : ∃ k ∈ s, v k ∉ W := by
    by_contra! hn
    have he := hd _ hn
    have hj' := mem_erase.mpr ⟨hij.symm,hj⟩
    have ht : t.card + 2 = s.card := by
      unfold t
      rw [card_erase_of_mem hj',card_erase_of_mem hi]
      have hge := card_pos.mpr (show (s.erase i).Nonempty from ⟨j,hj'⟩)
      rw [card_erase_of_mem hi] at hge
      omega
    omega
  obtain ⟨k,hk,hk'⟩ := hex
  obtain ⟨f,hf,hW⟩ := Submodule.exists_le_ker_of_notMem hk'
  obtain ⟨z,hz⟩ := dual_vector f
  have hz' (l) (hl : l ∈ s) (hli : l ≠ i) (hlj : l ≠ j) : v l ⬝ᵥ z = 0 := by
    rw [←hz]
    exact hW (Submodule.subset_span (mem_image.mpr
      ⟨l,mem_erase.mpr ⟨hlj,mem_erase.mpr ⟨hli,hl⟩⟩,rfl⟩))
  have hp := ho.sign (y := z) ⟨k,hk,by rwa [←hz]⟩ hz'
  have hn : v i ⬝ᵥ z ≠ 0 := fun e => by simp [e] at hp
  refine ⟨(v i ⬝ᵥ z)⁻¹ • z,by simp [dotProduct_smul,hn],?_,?_⟩
  · rw [dotProduct_smul,smul_eq_mul]
    apply pos_of_mul_pos_left _ (sq_nonneg (v i ⬝ᵥ z))
    convert hp using 1
    field_simp
  · exact fun l hl hli hlj => by simp [dotProduct_smul,hz' l hl hli hlj]

omit [Fintype ι] in
lemma switch (h : Bad c s v p) (ho : Optimal s v)
    (hd : ∀ W : Submodule ℝ (V κ), (∀ k ∈ s, v k ∈ W) → s.card ≤ 1 + finrank ℝ W) :
    ∃ a : ι → ℝ, (∀ i ∈ s, (a i)^2 = 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a i * a j) * (v i ⬝ᵥ v j) ≤ -1 := by
  classical
  obtain ⟨i,hi⟩ := h.nonempty
  choose! z hz hp hzz using pair_probe ho hd i hi
  let b := fun j => if i = j then (-1:ℝ) else v j ⬝ᵥ z j
  have hpos (j) (hj : j ∈ s) (hij : i ≠ j) :
      (b i * b j) * (v i ⬝ᵥ v j) < 0 := by
    simp only [b,ite_eq_left (Eq.refl i),ite_eq_right hij]
    nlinarith [hp j hj hij]
  have hn (j) (hj : j ∈ s) : b j ≠ 0 := by
    by_cases hij : i = j
    · simp [b,hij]
    · intro he
      have hh := hpos _ hj hij
      simp [he] at hh
  have ht (j) (hj : j ∈ s) (k) (hk : k ∈ s) (hjk : j ≠ k) :
      (b j * b k) * (v j ⬝ᵥ v k) < 0 := by
    by_cases hij : i = j
    · subst j
      exact hpos _ hk hjk
    by_cases hik : i = k
    · subst k
      rw [mul_comm (b j),dotProduct_comm]
      exact hpos _ hj hjk.symm
    let y := z j - z k
    have eq (l) : v l ⬝ᵥ y = v l ⬝ᵥ z j - v l ⬝ᵥ z k := dotProduct_sub _ _ _
    have hj' : v j ⬝ᵥ y = b j := by
      rw [eq,hzz k hk hik j hj (Ne.symm hij) hjk,sub_zero,show b j = _ from ite_eq_right hij]
    have hk' : v k ⬝ᵥ y = -b k := by
      rw [eq,hzz j hj hij k hk (Ne.symm hik) hjk.symm,zero_sub,show b k = _ from ite_eq_right hik]
    have hy (l) (hl : l ∈ s) (hlj : l ≠ j) (hlk : l ≠ k) : v l ⬝ᵥ y = 0 := by
      rw [eq]
      by_cases hli : l = i
      · subst l
        rw [hz j hj hij,hz k hk hik,sub_self]
      rw [hzz j hj hij l hl hli hlj,hzz k hk hik l hl hli hlk,sub_self]
    have he := ho.sign (y := y) ⟨j,hj,by rw [hj']; exact hn _ hj⟩ hy
    rw [hj',hk'] at he
    nlinarith
  let a := fun j => b j / |b j|
  have ha (j) (hj : j ∈ s) : (a j)^2 = 1 := by
    rw [show a j = _ from rfl,div_pow,sq_abs,div_self (pow_ne_zero 2 (hn j hj))]
  refine ⟨a,ha,?_⟩
  intro j hj k hk hjk
  have hl : (a j * a k) * (v j ⬝ᵥ v k) < 0 := by
    unfold a
    rw [div_mul_div_comm,div_mul_eq_mul_div]
    exact div_neg_of_neg_of_pos (ht j hj k hk hjk)
      (mul_pos (abs_pos.mpr (hn _ hj)) (abs_pos.mpr (hn _ hk)))
  have he : 1 ≤ ((a j * a k) * (v j ⬝ᵥ v k))^2 := by
    rw [mul_pow,mul_pow,ha _ hj,ha _ hk,one_mul,one_mul]
    exact h.pair _ hj _ hk
  nlinarith

omit [Fintype ι] in
lemma no_minimal (h : Bad c s v p) (hc : c < 1) (hp : 0 ≤ c)
    (hm : Minimal c s κ) : False := by
  classical
  obtain ⟨w,hw,ho⟩ := get_optimal h hp hc
  obtain ⟨q,u,hq,hu,he⟩ := saturate hw hc
  obtain ⟨a,ha,hs⟩ := switch hq ho (span_large hq hm hu he)
  let b := ∑ i ∈ s, (q i * a i) • w i
  have hneg (i) (hi : i ∈ s) : a i * (w i ⬝ᵥ b) < 0 := by
    have hl : (∑ j ∈ s.erase i, (a i * a j) * (w i ⬝ᵥ w j) * q j) ≤
        -∑ j ∈ s.erase i, q j := by
      rw [←sum_neg_distrib]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      simpa using mul_le_mul_of_nonneg_right (hs _ hi _ hj hne.symm) (hq.pos _ hj).le
    conv_rhs at hl => rw [sum_erase_eq_sub hi,hq.total]
    have eq : a i * (w i ⬝ᵥ b) = ∑ j ∈ s, (a i * a j)*(w i ⬝ᵥ w j)*q j := by
      simp only [b,dotProduct_sum,dotProduct_smul,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [eq,←sum_erase_add _ _ hi,←sq,ha _ hi]
    nlinarith [hq.tight hc i hi]
  have hlt : b ⬝ᵥ b < 0 := by
    conv_lhs => lhs; unfold b
    rw [sum_dotProduct]
    apply sum_neg (fun i hi => ?_) h.nonempty
    rw [smul_dotProduct,smul_eq_mul,mul_assoc]
    exact mul_neg_of_pos_of_neg (hq.pos _ hi) (hneg i hi)
  exact not_lt_of_ge (self_nn b) hlt

omit [Fintype ι] in
theorem impossible (h : Bad c s v p) (hp : 0 ≤ c) (hc : c < 1) : False := by
  classical
  induction s using Finset.strongInductionOn generalizing v p with
  | _ s ih =>
    exact no_minimal h hc hp (fun t w q ht hw => ih t ht hw)

open scoped MatrixOrder Matrix.Norms.L2Operator
variable [DecidableEq ι]

/-- The strict two-row statement. The hypotheses only require a contraction of trace
at most two, with positive diagonal excesses summing to more than one. -/
theorem fractional_pair_strict (P : Matrix ι ι ℝ) (hP : P.PosSemidef)
    (hI : (1-P).PosSemidef) (htr : P.trace ≤ 2) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hex : 1 < ∑ i, max (P i i - d i) 0) :
    ∃ i j, i ≠ j ∧ d i < P i i ∧ d j < P j j ∧
      (P i j)^2 < (P i i - d i) * (P j j - d j) := by
  let B := CFC.sqrt P
  have hb : Bᵀ = B := isHermitian_iff_isSymm.mp
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).1
  have hmul : B * B = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hgram (i j) : B i ⬝ᵥ B j = P i j := by
    have he : B * Bᵀ = P := by rw [hb,hmul]
    exact congrArg (fun M : Matrix ι ι ℝ => M i j) he
  have hcap (x : V ι) : (∑ i, (B i ⬝ᵥ x)^2) ≤ x ⬝ᵥ x := by
    have hh := (posSemidef_iff_dotProduct_mulVec.mp hI).2 x
    rw [star_trivial,sub_mulVec,one_mulVec,dotProduct_sub,sub_nonneg] at hh
    have he : Bᵀ * B = P := by rw [hb,hmul]
    rw [← he,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose] at hh
    simpa only [dotProduct,mulVec,sq] using hh
  let g := fun i => P i i - d i
  let s := univ.filter fun i => 0 < g i
  let L := ∑ i ∈ s, g i
  have hL : 1 < L := by
    unfold L s
    rw [sum_filter]
    simpa only [g,show ∀ a : ℝ, (if 0 < a then a else 0) = max a 0 from
      fun a => by split <;> simp_all only [max_def] <;> split <;> linarith] using hex
  have hL0 : 0 < L := by linarith
  have hg (i) (hi : i ∈ s) : 0 < g i := (mem_filter.mp hi).2
  let q := fun i => g i / L
  let w := fun i => (Real.sqrt (g i))⁻¹ • B i
  let a := (1+1/L)/2
  have ha : 1/L < a ∧ a < 1 := by
    have hl := (div_lt_one hL0).mpr hL
    unfold a
    constructor <;> linarith
  have hq : ∑ i ∈ s, q i = 1 := by
    unfold q
    rw [←sum_div,div_self hL0.ne']
  have hcost : weight s w q < 2*a := by
    have he : weight s w q = (∑ i ∈ s, P i i) / L := by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      simp only [q,w,smul_dotProduct,dotProduct_smul,smul_eq_mul,hgram]
      rw [←mul_assoc (Real.sqrt (g i))⁻¹,←sq,inv_pow,Real.sq_sqrt (hg i hi).le]
      have hn := (hg i hi).ne'
      field_simp
    have ht : (∑ i ∈ s, P i i) ≤ 2 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => hP.diag_nonneg)).trans htr
    rw [he]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right ht hL0.le)
      (by rw [show 2/L = 2*(1/L) by ring]; linarith [ha.1])
  have hcov (x : V ι) : energy s w q x ≤ a * (x ⬝ᵥ x) := by
    have he : energy s w q x = (∑ i ∈ s, (B i ⬝ᵥ x)^2) / L := by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      simp only [q,w,smul_dotProduct,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt (hg i hi).le]
      have hn := (hg i hi).ne'
      field_simp
    have ht : (∑ i ∈ s, (B i ⬝ᵥ x)^2) ≤ x ⬝ᵥ x :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)).trans (hcap x)
    rw [he]
    refine (div_le_div_of_nonneg_right ht hL0.le).trans ?_
    simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right ha.1.le (self_nn x)
  by_contra! hn
  have hpair (i) (hi : i ∈ s) (j) (hj : j ∈ s) : 1 ≤ (w i ⬝ᵥ w j)^2 := by
    have he : g i * g j ≤ (P i j)^2 := by
      by_cases h : i = j
      · subst j
        have hh := hd i
        have h0 := hg i hi
        unfold g at h0 ⊢
        nlinarith
      exact hn i j h (sub_pos.mp (hg i hi)) (sub_pos.mp (hg j hj))
    simp only [w,smul_dotProduct,dotProduct_smul,smul_eq_mul,hgram,mul_pow,inv_pow,
      Real.sq_sqrt (hg i hi).le,Real.sq_sqrt (hg j hj).le]
    rw [le_inv_mul_iff₀ (hg j hj),le_inv_mul_iff₀ (hg i hi),mul_one]
    exact he
  exact impossible (s := s) (p := q) (v := w) (c := a)
    ⟨fun i hi => div_pos (hg i hi) hL0,hq,hcost,hcov,hpair⟩
    ((one_div_pos.mpr hL0).trans ha.1).le ha.2

/-- Weighted two-row selection for any real positive contraction of trace two. -/
theorem fractional_pair (P : Matrix ι ι ℝ) (hP : P.PosSemidef)
    (hI : (1-P).PosSemidef) (htr : P.trace = 2) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i ≤ 1) :
    ∃ i j, i ≠ j ∧ d i ≤ P i i ∧ d j ≤ P j j ∧
      (P i j)^2 ≤ (P i i - d i) * (P j j - d j) := by
  let K := {t : ℝ | ∃ i j, i ≠ j ∧ t*d i ≤ P i i ∧ t*d j ≤ P j j ∧
      (P i j)^2 ≤ (P i i - t*d i) * (P j j - t*d j)}
  have hK : IsClosed K := by
    unfold K
    simp only [Set.ofPred_exists,Set.ofPred_and]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      (isClosed_const).inter ((isClosed_le ?_ continuous_const).inter
        ((isClosed_le ?_ continuous_const).inter (isClosed_le continuous_const ?_))) <;> fun_prop
  have hsub : Set.Ico 0 1 ⊆ K := by
    rintro t ⟨ht,ht'⟩
    have hw : 1 < ∑ i, max (P i i - t*d i) 0 := by
      apply lt_of_lt_of_le _ (sum_le_sum fun i _ => le_max_left (P i i - t*d i) (0:ℝ))
      rw [sum_sub_distrib,←mul_sum]
      change 1 < P.trace - t * ∑ i, d i
      nlinarith
    obtain ⟨i,j,hij,hi,hj,hij'⟩ := fractional_pair_strict P hP hI htr.le
      (fun i => t*d i) (fun i => mul_nonneg ht (hd i)) hw
    exact ⟨i,j,hij,hi.le,hj.le,hij'.le⟩
  have hz := closure_minimal hsub hK
  rw [closure_Ico zero_ne_one] at hz
  simpa [K] using hz (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

/-- The selected two-by-two principal submatrix dominates its diagonal target. -/
theorem fractional_pair_psd (P : Matrix ι ι ℝ) (hP : P.PosSemidef)
    (hI : (1-P).PosSemidef) (htr : P.trace = 2) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i ≤ 1) :
    ∃ e : Fin 2 ↪ ι, ((P-diagonal d).submatrix e e).PosSemidef := by
  obtain ⟨i,j,hij,hi,hj,hij'⟩ := fractional_pair P hP hI htr d hd hsum
  let e : Fin 2 ↪ ι := ⟨![i,j],by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [hij,hij.symm]⟩
  refine ⟨e,posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩⟩
  · have hs : (diagonal d).IsHermitian := by
      rw [isHermitian_iff_isSymm]
      ext k l
      by_cases h : k = l
      · subst l; simp
      · simp [h,Ne.symm h]
    exact (hP.1.sub hs).submatrix e
  intro x
  have hs : P j i = P i j := congrArg (fun M : Matrix ι ι ℝ => M i j)
    (isHermitian_iff_isSymm.mp hP.1)
  simp [star_trivial,dotProduct,mulVec,Fin.sum_univ_succ,submatrix_apply,show e 0 = i from rfl,show e 1 = j from rfl,hs,hij,hij.symm]
  have ha := mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (x 0))
  have hb := mul_nonneg (sub_nonneg.mpr hj) (sq_nonneg (x 1))
  have ht := mul_le_mul_of_nonneg_right hij' (sq_nonneg (x 0 * x 1))
  have clem (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z^2 ≤ a*b) :
      0 ≤ a+b+2*z := by
    by_contra! h
    nlinarith [sq_nonneg (a-b),mul_lt_mul_of_neg_right h (show 2*z < 0 by linarith)]
  have he := clem _ _ (P i j * (x 0 * x 1)) ha hb (by nlinarith)
  nlinarith

#print axioms fractional_pair_psd

end RA18.Direct
