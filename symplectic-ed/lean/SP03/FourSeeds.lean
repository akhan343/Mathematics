module
public import SP03.FourData

/-! Sixty-four regular points for any oriented support of size four. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

variable {n : Fin 4 → Idx m}
def datum (n : Fin 4 → Idx m) (i : Idx m) :=
  Function.extend n northD (fun k => Function.extend n southD (fun _ => 1) k.swap) i
def table (n : Fin 4 → Idx m) (t : Tag) : Idx m → V ℂ :=
  Function.extend n (vector t) (fun _ => 0)

def seed (n : Fin 4 → Idx m) (t : Tag) := make (params t.1) (table n t)

structure Oriented (n : Fin 4 → Idx m) : Prop where
  inj : Function.Injective n
  disj : ∀ i, (n i).swap ∉ Set.range n

theorem Oriented.data (o : Oriented n) (j : Fin 4) :
    datum n (n j)=northD j ∧ datum n (n j).swap=southD j := by
  refine ⟨o.inj.extend_apply _ _ _,?_⟩
  unfold datum
  rw [Function.extend_apply' _ _ _ (o.disj j),Sum.swap_swap,o.inj.extend_apply]

theorem Oriented.entry (o : Oriented n) (t : Tag) (j) : table n t (n j)=vector t j :=
  o.inj.extend_apply _ _ _

theorem outside (t : Tag) (i : Idx m) (k : i ∉ Set.range n) : table n t i=0 :=
  Function.extend_apply' _ _ _ k

theorem Oriented.valid (o : Oriented n) (t : Tag) :
    Valid (datum n) (point (seed n t)) (readV (seed n t)) := by
  rw [seed,make_point,make_read]
  constructor
  · intro i
    by_cases e : i ∈ Set.range n
    · obtain ⟨j,rfl⟩ := e
      rw [(o.data j).1,(o.data j).2,o.entry]
      exact (data_cell _ _).1.scale _
    · rw [outside t i e]
      simp [Cell]
  · rw [forms_on o.inj (outside t)]
    simp_rw [o.entry,vector,row_scale,factor_sq]
    exact balance _

theorem Oriented.nice (o : Oriented n) (t : Tag) :
    Nice n (datum n) (point (seed n t)) (readV (seed n t)) := by
  rw [seed,make_point,make_read]
  refine ⟨by norm_num [params],?_,?_,?_⟩
  · rw [show table n t ∘ n=vector t from funext (o.entry t)]
    exact seed_span t
  · intro j
    rw [(o.data j).1,(o.data j).2,o.entry]
    obtain ⟨i,k,l,_⟩ := (data_cell t.1 j).2.1
    exact ⟨i,k,l,by simpa [vector,direction] using factor_ne t j⟩
  · intro i e
    by_cases k : i.swap ∈ Set.range n
    · obtain ⟨j,w⟩ := k
      have l : i=(n j).swap := by rw [w,Sum.swap_swap]
      rw [l,Sum.swap_swap,(o.data j).1,(o.data j).2]
      exact (data_cell _ _).2.2.1
    unfold datum
    rw [Function.extend_apply' _ _ _ e,Function.extend_apply' _ _ _ k,
      Function.extend_apply' _ _ _ k,Sum.swap_swap,Function.extend_apply' _ _ _ e]
    generalize t.1 = b
    rcases b with ⟨_|_,_|_⟩ <;> norm_num [params,F,sign]

theorem Oriented.seed_inj (o : Oriented n) : Function.Injective (seed n) := by
  intro t s e
  have a := congrArg point e
  have b := congrArg readV e
  rw [seed,seed,make_point,make_point] at a
  rw [seed,seed,make_read,make_read] at b
  exact tag_inj a (funext fun j => (o.entry t j).symm.trans ((congrFun b _).trans (o.entry s j)))

theorem Oriented.independent (o : Oriented n) {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d) :
    ∃ x : Tag → X m, Function.Injective x ∧
      ∀ i, Nice n d (point (x i)) (readV (x i)) ∧ Valid d (point (x i)) (readV (x i)) := by
  have c (i j : Idx m) : ContDiff ℂ 1 (fun d : Idx m → ℂ => diagonal d i j) := by
    by_cases e : i=j <;> simp [e] <;> fun_prop
  obtain ⟨e,y,q,u,r⟩ := deform diagonal c (datum n) (seed n) o.seed_inj
    (fun i => (good (o.valid i) (o.nice i)).zero) (fun i => rigid o.inj (o.nice i) (o.valid i))
    (fun d x => Nice n d (point x) (readV x)) (fun i => nice_near (o.nice i))
  obtain ⟨f,b⟩ := conjugate q a
  have w : f ∘ e=d := funext b
  refine ⟨fun j => f ∘ y j,fun _ _ h => u (funext fun k => f.injective (congrFun h k)),?_⟩
  intro i
  rw [← w]
  have k := (r i).2
  rw [rows_apply,stdJ,← valid_iff] at k
  exact ⟨nice_map f (r i).1,valid_map f k⟩

end SP03.Series.Gauge.Slice.Four
end
