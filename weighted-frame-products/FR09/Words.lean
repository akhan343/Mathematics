module
public import FR09.Cube

/-!
# Odd powers of a fourth-root signal at fixed phase

Paths on states 0,1 have transitions 00 = W, 01 = I (impulse), 10 = J (one).
In each path the W factors alternate between f and -conj f counting from
the right. In the Fourier domain I and J exchange roles. At odd length
the trace consists of exactly one active path on every nonzero tuple.
-/
@[expose] public section
noncomputable section

namespace FR09.QS.Words
open Cube

variable {G H : Type}

def tensor (a : G → ℂ) (b : H → ℂ) (x : G × H) := a x.1 * b x.2

def ker (D : G → G → ℂ) (E : H → H → ℂ) (k : G × H) := tensor (D k.1) (E k.2)

theorem sum_tensor [Fintype G] [Fintype H] (a : G → ℂ) (b : H → ℂ) :
    ∑ j, tensor a b j = (∑ i, a i) * (∑ i, b i) := by
  simp only [tensor, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem ft_tensor [Fintype G] [Fintype H] (D : G → G → ℂ) (E : H → H → ℂ)
    (a : G → ℂ) (b : H → ℂ) (k : G × H) :
    ft (ker D E) (tensor a b) k = ft D a k.1 * ft E b k.2 := by
  unfold ft
  rw [← sum_tensor (fun i => a i * D k.1 i) (fun i => b i * E k.2 i)]
  apply Finset.sum_congr rfl
  intros
  simp only [ker,tensor]
  ring

variable [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]
  {D : G → G → ℂ} {E : H → H → ℂ} {f h : G → ℂ} {a u : H → ℂ}
  {g : ℂ} {r : ℝ}

structure Pair (D : G → G → ℂ) (a u : G → ℂ) (w z s t : ℂ) : Prop where
  spec : ∀ k, ft D a k = w * u k
  conj : ∀ k, ft D (fun i => star (a i)) k = z * star (u k)
  sq : ∀ k, ft D (fun i => a i ^ 2) k = s * u k ^ 2
  neg : ∀ i, a (-i) = t * a i

variable {w z s t w' z' s' t' : ℂ}

omit [DecidableEq G] [DecidableEq H] in
theorem Pair.prod (p : Pair D f h w z s t) (q : Pair E a u w' z' s' t') :
    Pair (ker D E) (tensor f a) (tensor h u) (w*w') (z*z') (s*s') (t*t') := by
  constructor
  · intro k
    rw [ft_tensor,p.spec,q.spec]
    unfold tensor
    ring
  · intro k
    have e : (fun i => star (tensor f a i)) =
        tensor (fun i => star (f i)) (fun i => star (a i)) := by
      funext i
      simp only [tensor,star_mul']
    rw [e,ft_tensor,p.conj,q.conj]
    simp only [tensor,star_mul']
    ring
  · intro k
    have e : (fun i => tensor f a i ^ 2) =
        tensor (fun i => f i ^ 2) (fun i => a i ^ 2) := by
      funext i
      simp only [tensor,mul_pow]
    rw [e,ft_tensor,p.sq,q.sq]
    unfold tensor
    ring
  · intro i
    simp only [tensor,Prod.fst_neg,Prod.snd_neg,p.neg,q.neg]
    ring

omit [DecidableEq H] in
theorem Pair.join {b v : H → ℂ} (p : Pair E a u w z s t) (q : Pair E b v w z s t)
    (ha : ∀ x, a x = 0 ∨ b x = 0) (hu : ∀ x, u x = 0 ∨ v x = 0) :
    Pair E (a+b) (u+v) w z s t := by
  constructor
  · intro k
    rw [ft_sum,p.spec,q.spec,Pi.add_apply,mul_add]
  · intro k
    have e : (fun i => star ((a+b) i)) =
        (fun i => star (a i)) + (fun i => star (b i)) := by
      funext i
      simp
    rw [e,ft_sum,p.conj,q.conj,Pi.add_apply,star_add,mul_add]
  · intro k
    have e : (fun i => (a+b) i ^ 2) =
        (fun i => a i ^ 2) + (fun i => b i ^ 2) := by
      funext i
      rcases ha i with hi|hi <;> simp [hi]
    rw [e,ft_sum,p.sq,q.sq]
    rcases hu k with hk|hk <;> simp [hk]
  · intro i
    rw [Pi.add_apply,p.neg,q.neg,Pi.add_apply,mul_add]

def phase (p : Bool) (g : ℂ) : ℂ := if p then g else 1

def Entry (D : G → G → ℂ) (a u : G → ℂ) (g s : ℂ) (p : Bool) :=
  Pair D a u (s * phase p g) (s * phase p (-star g)) s (phase p (-1))

def W (p : Bool) (f : G → ℂ) (i : G) := if p then -star (f i) else f i
def U (p : Bool) (h : G → ℂ) (i : G) := if p then star (h i) else h i

theorem odd_pair (m : Model D f h g r) :
    Pair D f h (r*g) (-r*star g) r (-1) := by
  refine ⟨m.spec,m.specStar,m.specSq,?_⟩
  intro i
  rw [m.odd,neg_one_mul]

theorem bar_pair (m : Model D f h g r) :
    Pair D (W true f) (U true h) (r*star g) (-r*g) r (-1) := by
  constructor
  · intro k
    have hk := m.specStar k
    simp only [W,U,ite_true,ft,neg_mul,Finset.sum_neg_distrib] at hk ⊢
    rw [hk,neg_neg]
  · intro k
    have hk := m.spec k
    simp only [W,U,ite_true,ft,star_neg,star_star,neg_mul,Finset.sum_neg_distrib] at hk ⊢
    rw [hk]
  · intro k
    have e (i : G) : W true f i ^ 2 = f i ^ 2 := by
      simp only [W,ite_true,neg_sq]
      by_cases hi : i = 0
      · simp [hi,m.fz]
      exact star_sq (.inr (m.ff i hi))
    have e' : U true h k ^ 2 = h k ^ 2 := by
      simp only [U,ite_true]
      by_cases hk : k = 0
      · simp [hk,m.hz]
      exact star_sq (.inr (m.hf k hk))
    simp only [e,e',m.specSq]
  · intro i
    simp [W,m.odd]

omit [DecidableEq H] in
theorem prefixW {p : Bool} (m : Model D f h g r) (q : Entry E a u g s p) :
    Entry (ker D E) (tensor (W p f) a) (tensor (U p h) u) g (r*s) (!p) := by
  have he : g * starRingEnd ℂ g = 1 := by simp [Complex.mul_conj', m.unit]
  unfold Entry at *
  cases p
  · convert (odd_pair m).prod q using 1 <;> first | rfl | simp [phase]
    all_goals ring
  · convert (bar_pair m).prod q using 1 <;> simp [phase] <;>
      linear_combination -(r : ℂ) * s * he

theorem pairI (m : Model D f h g r) : Pair D (impulse G) 1 1 1 1 1 := by
  have e (i : G) : star (impulse G i) = impulse G i := by simp [impulse]
  have e' (i : G) : impulse G i ^ 2 = impulse G i := by
    simp [impulse]
  constructor
  · intro k
    simp [ft_impulse m.zero]
  · intro k
    simp [e,ft_impulse m.zero]
  · intro k
    simp [e',ft_impulse m.zero]
  · intro i
    simp [impulse]

omit [DecidableEq H] in
theorem prefixI {p : Bool} (m : Model D f h g r) (q : Entry E a u g s p) :
    Entry (ker D E) (tensor (impulse G) a) (tensor 1 u) g s p := by
  unfold Entry at *
  simpa only [one_mul] using (pairI m).prod q

theorem pairJ (m : Model D f h g r) : Pair D 1 (impulse G) ((r:ℂ)^2) ((r:ℂ)^2) ((r:ℂ)^2) 1 := by
  have e (i : G) : star (impulse G i) = impulse G i := by simp [impulse]
  have e' (i : G) : impulse G i ^ 2 = impulse G i := by simp [impulse]
  constructor
  · intro k
    simp [ft,m.row]
  · intro k
    simp [ft,m.row,e]
  · intro k
    simp [ft,m.row,e']
  · intro i
    simp

omit [DecidableEq H] in
theorem prefixJ {p : Bool} (m : Model D f h g r) (q : Entry E a u g s p) :
    Entry (ker D E) (tensor 1 a) (tensor (impulse G) u) g ((r:ℂ)^2*s) p := by
  unfold Entry at *
  simpa only [one_mul,mul_assoc] using (pairJ m).prod q

/-- Exactly one active path with value a fourth root. -/
def Hit (x y : ℂ) := (fourth x ∧ y = 0) ∨ (x = 0 ∧ fourth y)

/-- At zero the automaton swaps states at each step. On a nonzero tuple its
two rows terminate at the same state. For the dual apply this to the transpose. -/
def Mask {X : Type} [Zero X] (x : X) (p : Bool) (a b c d : ℂ) :=
  Hit a b ∧ Hit c d ∧
    ((x = 0 → ((p = true → a = 0 ∧ d = 0) ∧ (p = false → b = 0 ∧ c = 0))) ∧
      (x ≠ 0 → ((a = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0))))

lemma Hit.disj {a b : ℂ} (h : Hit a b) : a = 0 ∨ b = 0 := by
  rcases h with ⟨_,hb⟩|⟨ha,_⟩
  · exact Or.inr hb
  · exact Or.inl ha

lemma Hit.wrap {a b w : ℂ} (h : Hit a b) (k : fourth w) : fourth (w*a + b) := by
  rcases h with ⟨ha,rfl⟩|⟨rfl,hb⟩
  · rw [add_zero]
    exact fourth_mul k ha
  · rwa [mul_zero,zero_add]

lemma Hit.scale {a b w z : ℂ} (h : Hit a b) (k : fourth w) (l : fourth z) :
    Hit (w*a) (z*b) := by
  rcases h with ⟨ha,rfl⟩|⟨rfl,hb⟩
  · exact Or.inl ⟨fourth_mul k ha,mul_zero _⟩
  · exact Or.inr ⟨mul_zero _,fourth_mul l hb⟩

lemma Hit.flip {a b : ℂ} (h : Hit a b) : Hit b a := by
  unfold Hit at *
  tauto

lemma fourth_nz {a : ℂ} (ha : fourth a) : a ≠ 0 := by
  rcases ha with rfl|rfl|rfl|rfl <;> simp

lemma Hit.left {a b : ℂ} (h : Hit a b) (hb : b = 0) : fourth a := by
  exact h.elim And.left fun q => False.elim (fourth_nz q.2 hb)

lemma Mask.trace {X : Type} [Zero X] {x : X} {a b c d : ℂ}
    (h : Mask x true a b c d) (hx : x ≠ 0) : Hit a d := by
  rcases h.2.2.2 hx with ⟨ha,hc⟩|⟨hb,hd⟩
  · exact Or.inr ⟨ha,h.2.1.flip.left hc⟩
  · exact Or.inl ⟨h.1.left hb,hd⟩

lemma Mask.disj {X : Type} [Zero X] {x : X} {a b c d : ℂ}
    (h : Mask x true a b c d) : a = 0 ∨ d = 0 := by
  by_cases hx : x = 0
  · exact Or.inl ((h.2.2.1 hx).1 rfl).1
  exact (h.trace hx).disj

lemma Mask.stepTime {X Y : Type} [Zero X] [Zero Y] {x : X} {y : Y}
    {p : Bool} {a b c d w z i : ℂ}
    (h : Mask y p a b c d)
    (h0 : x = 0 → w = 0 ∧ z = 0 ∧ i = 1)
    (h1 : x ≠ 0 → fourth w ∧ fourth z ∧ i = 0) :
    Mask (x,y) (!p) (w*a+i*c) (z*b+i*d) a b := by
  by_cases hx : x = 0
  · obtain ⟨rfl,rfl,rfl⟩ := h0 hx
    simp only [zero_mul,one_mul,zero_add]
    refine ⟨h.2.1,h.1,?_,?_⟩
    · intro he
      have hy : y = 0 := congrArg Prod.snd he
      cases p <;> simp_all [Mask]
    · intro he
      have hy : y ≠ 0 := fun hy => he (by simp [hx,hy])
      rcases h.2.2.2 hy with ⟨ha,hc⟩|⟨hb,hd⟩
      · exact Or.inl ⟨hc,ha⟩
      · exact Or.inr ⟨hd,hb⟩
  · obtain ⟨hw,hz,rfl⟩ := h1 hx
    simp only [zero_mul,add_zero]
    refine ⟨h.1.scale hw hz,h.1,fun he => ?_,fun _ => ?_⟩
    · exact False.elim (hx (congrArg Prod.fst he))
    · rcases h.1.disj with ha|hb
      · exact Or.inl ⟨by rw [ha,mul_zero],ha⟩
      · exact Or.inr ⟨by rw [hb,mul_zero],hb⟩

lemma Mask.stepFreq {X Y : Type} [Zero X] [Zero Y] {x : X} {y : Y}
    {p : Bool} {a b c d w z i : ℂ}
    (h : Mask y p a c b d)
    (h0 : x = 0 → w = 0 ∧ z = 0 ∧ i = 1)
    (h1 : x ≠ 0 → fourth w ∧ fourth z ∧ i = 0) :
    Mask (x,y) (!p) (w*a+c) (i*a) (z*b+d) (i*b) := by
  by_cases hx : x = 0
  · obtain ⟨rfl,rfl,rfl⟩ := h0 hx
    simp only [zero_mul,one_mul,zero_add]
    refine ⟨h.1.flip,h.2.1.flip,?_,?_⟩
    · intro he
      have hy : y = 0 := congrArg Prod.snd he
      cases p <;> simp_all [Mask]
    · intro he
      have hy : y ≠ 0 := fun hy => he (by simp [hx,hy])
      exact (h.2.2.2 hy).symm
  · obtain ⟨hw,hz,rfl⟩ := h1 hx
    simp only [zero_mul]
    refine ⟨Or.inl ⟨h.1.wrap hw,rfl⟩,Or.inl ⟨h.2.1.wrap hz,rfl⟩,
      fun he => ?_,fun _ => Or.inr ⟨rfl,rfl⟩⟩
    exact False.elim (hx (congrArg Prod.fst he))


lemma Mask.base {X : Type} [Zero X] [DecidableEq X]
    (f : X → ℂ) (fz : f 0 = 0) (ff : ∀ j, j ≠ 0 → fourth (f j)) (x : X) :
    Mask x true (f x) (impulse X x) 1 0 := by
  have hu : fourth 1 := Or.inl rfl
  by_cases hx : x = 0
  · simp [hx,fz,Mask,Hit,impulse,hu]
  · simp [hx,ff x hx,Mask,Hit,impulse,hu]

/-- Four boundary states in each domain. The scale t is the norm parameter
for a suffix one shorter than the full path. -/
structure Paths (E : H → H → ℂ) (a b c d u v y z : H → ℂ) (g : ℂ) (r t : ℝ)
    (p : Bool) : Prop where
  pos : 0 < r * t
  size : (r*t)^2 = Fintype.card H
  unit : ‖g‖ = 1
  zero : ∀ k, E k 0 = 1
  add : ∀ k x y, E k (x+y) = E k x * E k y
  row : ∀ k, ∑ j, E k j = ((r*t : ℝ) : ℂ)^2 * impulse H k
  col : ∀ j, ∑ k, E k j = ((r*t : ℝ) : ℂ)^2 * impulse H j
  time : ∀ x, Mask x p (a x) (b x) (c x) (d x)
  freq : ∀ x, Mask x p (u x) (y x) (v x) (z x)
  sw : Entry E a u g (r*t) p
  si : Entry E b v g t (!p)
  sj : Entry E c y g ((r:ℂ)^2*t) (!p)
  sx : Entry E d z g (r*t) p

theorem start (m : Model D f h g r) :
    Paths D f (impulse G) 1 0 h 1 (impulse G) 0 g r 1 true := by
  constructor
  · simpa using m.pos
  · simpa using m.size
  · exact m.unit
  · exact m.zero
  · exact m.add
  · simpa using m.row
  · simpa using m.col
  · exact Mask.base f m.fz m.ff
  · exact Mask.base h m.hz m.hf
  · simpa [Entry,phase] using odd_pair m
  · simpa [Entry,phase] using pairI m
  · simpa [Entry,phase] using pairJ m
  · constructor <;> intro k <;> simp [ft]

omit [DecidableEq H] in
theorem extendEntry {p : Bool} {c y : H → ℂ}
    (m : Model D f h g r) (ha : Entry E a u g s p) (hc : Entry E c y g (r*s) (!p))
    (hu : ∀ x, u x = 0 ∨ y x = 0) :
    Entry (ker D E) (tensor (W p f) a + tensor (impulse G) c)
      (tensor (U p h) u + tensor 1 y) g (r*s) (!p) := by
  unfold Entry
  apply Pair.join (prefixW m ha) (prefixI m hc)
  · intro x
    by_cases hx : x.1 = 0
    · left
      simp [tensor,W,hx,m.fz]
    · right
      simp [tensor,impulse,hx]
  · intro x
    rcases hu x.2 with hx|hx
    · left
      simp [tensor,hx]
    · right
      simp [tensor,hx]

omit [Fintype G] [Fintype H] in
theorem impulse_tensor (x : G × H) :
    impulse (G × H) x = impulse G x.1 * impulse H x.2 := by
  rcases x with ⟨x,y⟩
  simp [impulse]
  split_ifs <;> simp_all


variable {b c d v y z₁ : H → ℂ} {t₁ : ℝ} {p : Bool}

theorem step (m : Model D f h g r) (q : Paths E a b c d u v y z₁ g r t₁ p) :
    Paths (ker D E)
      (tensor (W p f) a + tensor (impulse G) c)
      (tensor (W (!p) f) b + tensor (impulse G) d)
      (tensor 1 a)
      (tensor 1 b)
      (tensor (U p h) u + tensor 1 y)
      (tensor (U (!p) h) v + tensor 1 z₁)
      (tensor (impulse G) u)
      (tensor (impulse G) v)
      g r (r*t₁) (!p) := by
  constructor
  · exact mul_pos m.pos q.pos
  · rw [mul_pow,m.size,q.size,Fintype.card_prod,Nat.cast_mul]
  · exact m.unit
  · intro k
    simp [ker,tensor,m.zero,q.zero]
  · intro k x x'
    simp only [ker,tensor,Prod.fst_add,Prod.snd_add,m.add,q.add]
    ring
  · intro k
    unfold ker
    rw [sum_tensor,m.row,q.row,impulse_tensor]
    push_cast
    ring
  · intro j
    change (∑ k, tensor (fun x => D x j.1) (fun x => E x j.2) k) = _
    rw [sum_tensor,m.col,q.col,impulse_tensor]
    push_cast
    ring
  · rintro ⟨x,j⟩
    simp only [Pi.add_apply,tensor,Pi.one_apply,one_mul]
    apply Mask.stepTime (q.time j)
    · intro hx
      simp [W,impulse,hx,m.fz]
    · intro hx
      have hx' := m.ff x hx
      have hw := fourth_neg_star hx'
      cases p <;> simp [W,impulse,hx,hx'] <;> exact hw
  · rintro ⟨x,j⟩
    simp only [Pi.add_apply,tensor,Pi.one_apply,one_mul]
    apply Mask.stepFreq (q.freq j)
    · intro hx
      simp [U,impulse,hx,m.hz]
    · intro hx
      have hx' := m.hf x hx
      have hw := fourth_star hx'
      cases p <;> simp [U,impulse,hx,hx'] <;> exact hw
  · rw [Complex.ofReal_mul]
    apply extendEntry m q.sw _ (fun x => (q.freq x).1.disj)
    rw [← mul_assoc,← sq]
    exact q.sj
  · rw [Complex.ofReal_mul]
    exact extendEntry m q.si (by rw [Bool.not_not]; exact q.sx)
      (fun x => (q.freq x).2.1.disj)
  · rw [Complex.ofReal_mul,Bool.not_not]
    exact prefixJ m q.sw
  · rw [Complex.ofReal_mul,← mul_assoc,← sq]
    exact prefixJ m q.si

theorem trace (q : Paths E a b c d u v y z₁ g r t₁ true) :
    Model E (a+d) (u+z₁) g (r*t₁) := by
  have hh := Pair.join q.sw q.sx (fun x => (q.time x).disj) (fun x => (q.freq x).disj)
  refine ⟨q.pos,q.size,q.unit,q.zero,q.add,q.row,q.col,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨e,e'⟩ := ((q.time 0).2.2.1 rfl).1 rfl
    simp [e,e']
  · obtain ⟨e,e'⟩ := ((q.freq 0).2.2.1 rfl).1 rfl
    simp [e,e']
  · intro i hi
    simpa using ((q.time i).trace hi).wrap (w := 1) (Or.inl rfl)
  · intro i hi
    simpa using ((q.freq i).trace hi).wrap (w := 1) (Or.inl rfl)
  · simpa [phase] using hh.neg
  · simpa [phase] using hh.spec
  · simpa [phase] using hh.conj
  · simpa using hh.sq

/-- A path table of odd length 2k+1. -/
theorem build (m : Model D f h g r) (k : ℕ) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
      (E : H → H → ℂ) (a b c d u v y z : H → ℂ) (t : ℝ),
      Fintype.card H = Fintype.card G ^ (2*k+1) ∧ Paths E a b c d u v y z g r t true := by
  induction k with
  | zero =>
    refine ⟨G,inferInstance,inferInstance,inferInstance,_,_,_,_,_,_,_,_,_,_,?_,start m⟩
    simp
  | succ k ih =>
    obtain ⟨X,ag,fg,dg,F,A,B,C,L,P,Q,R,S,T,hc,hh⟩ := ih
    refine ⟨G × G × X,inferInstance,inferInstance,inferInstance,_,_,_,_,_,_,_,_,_,_,?_,
      step m (step m hh)⟩
    rw [Fintype.card_prod,Fintype.card_prod,hc,show 2*(k+1)+1 = 2*k+1+2 by omega,
      pow_add]
    ring

end FR09.QS.Words

namespace FR09.QS

/-- At every odd power the additive group can be lifted without changing
the normalized Fourier phase or the transform law for the pointwise square. -/
theorem Available.odd_power {n : ℕ} {g : ℂ} (h : Available n g) (k : ℕ) :
    Available (n^(2*k+1)) g := by
  obtain ⟨G,ag,fg,de,D,a,b,r,hc,hm⟩ := h
  obtain ⟨X,ax,fx,dx,E,A,B,C,L,P,Q,R,S,T,hs,hh⟩ := Words.build hm k
  exact ⟨X,ax,fx,dx,E,_,_,_,by rw [hs,hc],Words.trace hh⟩

#print axioms Available.odd_power

end FR09.QS

