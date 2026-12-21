module
public import SP03.MergeAtom

/-! Polynomial numerators and denominators for one flag. Scalar evaluation commutes with all pivot transitions. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
namespace Form

def regular (L : List ℤ) : Form :=
  L.foldl (fun a w => (a*(t+invSmall w)).trim) 1

def endAt (p : Plane) (s : State) : Form :=
  let k := (free s).length
  if live p s then
    (tpow (k+1)*regular ((s.left.erase p.a).map (· - p.z))).trim
  else tpow k

def interaction (Y S : List ℤ) (x : ℤ) : Form :=
  Y.foldl (fun a y => (a * (if S.contains y then pos (x+y) else neg (x+y))).trim) 1

def chern (L Y : List ℤ) : Form :=
  L.foldl (fun a x => (a * (Y.foldl (fun b y => (b*invSeries (x+y)).trim) 1)).trim) 1

theorem fold {α β : Type} {x : Form} {y : ℕ} {l : List α} {m : List β}
    {f : Form → α → Form} {g : ℕ → β → ℕ} (u : α → β) (a : m=l.map u)
    (h : ∀ b v, (f b v).n = g b.n (u v)) (e : x.n=y) :
    (l.foldl f x).n=m.foldl g y := by
  subst y m
  induction l generalizing x with
  | nil => rfl
  | cons v l ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons, ih,h]

theorem simpleFold {α : Type} {x : Form} {y : ℕ} {l : List α}
    {f : Form → α → Form} {g : ℕ → α → ℕ}
    (h : ∀ b v, (f b v).n = g b.n v) (e : x.n=y) :
    (l.foldl f x).n=l.foldl g y := fold id (by simp) h e

@[simp] theorem regular_n (L : List ℤ) : (regular L).n = ordinary L := by
  unfold regular ordinary
  exact simpleFold (fun _ _ => by simp [n_small]) rfl

@[simp] theorem endAt_n (p : Plane) (s : State) : (endAt p s).n=stop p s := by
  unfold endAt stop
  split <;> simp

@[simp] theorem interaction_n (Y S : List ℤ) (x : ℤ) :
    (interaction Y S x).n=interact Y S x := by
  unfold interaction interact
  refine simpleFold ?_ rfl
  intro b v
  split <;> simp [pos,neg_n]

@[simp] theorem chern_n (L Y : List ℤ) : (chern L Y).n=tensor L Y := by
  unfold chern tensor
  refine simpleFold ?_ rfl
  intro b v
  simp only [trim_n,times_n]
  rw [show ((Y.foldl (fun d y => (d*invSeries (v+y)).trim) (1:Form)).n) =
    Y.foldl (fun h y => (h*series (v+y))%md) 1 from simpleFold (fun _ _ => by simp [series_n]) rfl]

structure Arc where
  pivot : List ℤ
  height : ℤ
  weight : Form

def Arc.erase (a : Arc) : Step := ⟨a.pivot,a.height,a.weight.n⟩

def routes (p : Plane) (s : State) : List (State × Arc) :=
  let l := free s
  let k := live p s
  let u := p.a + p.z
  let empty : List (State × Arc) := if k then [(⟨s.left,true⟩,⟨[],u,1⟩)] else []
  empty ++ l.map fun (i,j) =>
    let h := i+j
    let pivot := if i == j then [i] else [i,j]
    let rem := s.left.filter fun x => !pivot.contains x
    let tang := ((l.erase (i,j)).filter fun (x,y) =>
      pivot.contains x || pivot.contains y).map fun (x,y) => x+y-h
    let more :=
      if k then
        let endU := if pivot.contains p.a || rem.length == 1 then [u-h] else []
        endU ++ ((s.left.erase p.a).filter fun y =>
          pivot.contains y || pivot.contains p.a).map (· - p.z)
      else []
    (⟨rem,s.full⟩,⟨pivot,h,regular (tang ++ more)⟩)

def trimRoute (e : State × Arc) := (e.1,e.2.erase)

theorem routes_eq (p : Plane) (s : State) :
    exits p s=(routes p s).map trimRoute := by
  simp only [exits,routes,List.map_append,List.map_map]
  split <;> simp [Function.comp_def,trimRoute,Arc.erase]

end Form
end

end SP03.Merge
