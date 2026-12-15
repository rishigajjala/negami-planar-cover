import Geometry
import Strips

/-!
The physical labels at a port precede all indexing and all weight choices.
The uncompressed occurrence list may be arbitrarily long.  A gap stores
only interior occurrences, except at a retained site, where it supplies
the single sector at the site.
-/

namespace Negami.Physical

open Words Weights

abbrev Trace := List (Letter × Bool)

structure Item where
  port : Ordinary.Port
  site : Letter
  bit : Bool
  rays : Word
  gap : Trace
  deriving Repr, DecidableEq

abbrev Disk := List Item

def marked (w : Trace) : Word :=
  (w.filter Prod.snd).map Prod.fst

/-- Which peripheral label can be reached along a bare edge? -/
def wants (a : Item) (x : Letter) : Prop :=
  (a.port = .b ∧ a.rays = [x]) ∨
  (a.port = .s ∧ axis a.site ≠ axis x ∧ x ∉ a.rays)

def Compatible (a b : Item) : Prop :=
  (wants a b.site ∧ wants b a.site) ∨
  (a.site = b.site ∧
    ((((a.port = .t ∧ b.port = .l) ∨ (a.port = .l ∧ b.port = .t)) ∧ a.rays = b.rays) ∨
    (a.port = .d ∧ b.port = .d ∧ a.bit ≠ b.bit ∧
      ∀ x : Letter, axis a.site ≠ axis x → x ∈ a.rays ∨ x ∈ b.rays)))

instance (a : Item) (x : Letter) : Decidable (wants a x) := by
  unfold wants
  infer_instance

instance (a b : Item) : Decidable (Compatible a b) := by
  unfold Compatible
  infer_instance

def emitted (a b : Item) : Trace :=
  (if a.port = .s then [(a.site, !a.bit)] else []) ++
  a.gap ++ (if b.port = .s ∨ b.port = .d then [(b.site, b.bit)] else [])

def turn {α : Type} (xs ys : List α) : Prop :=
  ∃ a b, xs = a ++ b ∧ ys = b ++ a

theorem turn.refl {α : Type} (xs : List α) : turn xs xs := ⟨[], xs, rfl, by simp⟩

/-- All four neighbors, without choosing a cyclic starting convention. -/
def Four (x a b c d : Letter) : Prop :=
  ∀ y : Letter, axis x ≠ axis y → y ∈ [a,b,c,d]

def single (x a : Letter) (marked : Bool) : Item :=
  ⟨.b, x, false, [a], [(x,marked)]⟩

def pair (x a b : Letter) (marked : Bool) : Item :=
  ⟨.t, x, false, [a,b], [(x,marked)]⟩

def kept4 (x a b c d : Letter) : Disk :=
  [single x a false, single x b false, single x c false, single x d true]

def kept3 (x a b c d : Letter) (j : Fin 3) : Disk :=
  match j with
  | 0 => [pair x a b false, single x c false, single x d true]
  | 1 => [single x a false, pair x b c false, single x d true]
  | 2 => [single x a false, single x b false, pair x c d true]

def separated (a b c d : Letter) (j : Fin 3) : Prop :=
  match j with
  | 0 => axis a ≠ axis b
  | 1 => axis b ≠ axis c
  | 2 => axis c ≠ axis d

def dots (gap : Word) : Trace := gap.map (·,true)

/-- A tip joins a retained site (0), or another tip with incoming bit
false (1) or true (2). -/
def tip (x a b : Letter) (style : Fin 3) (gap : Word := []) : Item :=
  ⟨if style = 0 then .l else .d, x, style == 2, [a,b], dots gap⟩

def shoulder (x a b c : Letter) (u : Bool) (gap : Word := []) : Item :=
  ⟨.s, x, u, [a,b,c], dots gap⟩

def Item.rename (f : Frame) (a : Item) : Item :=
  ⟨a.port, f.f a.site, a.bit, a.rays.map f.f, a.gap.map fun w => (f.f w.1,w.2)⟩

def triangle (a b c : Letter) (i j k : Fin 3) : Disk :=
  [tip a b c i, tip b c a j, tip c a b k]

def claw (a b c x y z : Letter) (i j k : Fin 3) : Disk :=
  [tip x a c i [a], tip y b a j [b], tip z c b k [c]]

def square (a b c d x y z w : Letter) (i j k l : Fin 3) : Disk :=
  [tip x a d i [a], tip y b a j [b], tip z c b k [c], tip w d c l [d]]

def triple (a b c : Letter) : Prop :=
  axis a ≠ axis b ∧ axis b ≠ axis c ∧ axis c ≠ axis a

def opposite (a b : Letter) : Prop := axis a = axis b ∧ a ≠ b

def rim (a b : Item) : Prop := a.port = .d ∧ b.port = .d

def bare (a : Item) : Prop := a.port = .b ∨ a.port = .s

variable {P : Type} (M : Incidence P) (item : P → Item)

def trace (u : List P) : Trace :=
  u.flatMap fun a => emitted (item a) (item (M.rot a))

structure Boundary (u : List P) : Prop where
  partition : ∃ marks : List (Nat × Letter), marked (trace M item u) = marks.map Prod.snd ∧
    Stars Prod.fst Prod.snd marks ∧ Noncrossing Prod.fst marks
  empty : marked (trace M item u) = [] →
    Ordinary.Window ((trace M item u).map Prod.fst) ∧
    ((∃ a ∈ u, bare (item a)) ∨ ((∀ a ∈ u, rim (item a) (item (M.rot a))) ∧
        5 ≤ (trace M item u).length))

end Negami.Physical

namespace Negami.Physical
open Words Weights
open Strip (bank lab)

/-- Even and odd banks omit their two endpoints. -/
def evenGap (m : Nat) (rev : Bool) := bank rev 2 ((m-1)/2)
def oddGap (m : Nat) (rev : Bool) := bank rev 3 ((m-2)/2)

/-- The colors have not yet been assigned. l,r independently choose the
two tips. The two booleans specify the arrival marks at v₁ and vₘ. -/
def unlabelledStrip (m : Nat) (rev : Bool) (l r : Fin 3) (s t : Bool) : Disk :=
  let A := lab 0
  let B := lab 1
  let C := lab 2
  let D := lab 3
  let R := lab (m+1)
  let X := lab m
  let Y := lab (m-1)
  let Z := lab (m-2)
  if rev then
    if m % 2 = 0 then
      [tip A B C l, shoulder B D C A s (oddGap m false),
        tip R X Y r, shoulder X Z Y R t (evenGap m true)]
    else
      [tip A B C l, shoulder B D C A s (oddGap m false),
        shoulder X R Y Z t, tip R Y X r (evenGap m true)]
  else
    if m % 2 = 0 then
      [tip A C B l (evenGap m false), shoulder X R Y Z t,
        tip R Y X r (oddGap m true), shoulder B A C D s]
    else
      [tip A C B l (evenGap m false), tip R X Y r,
        shoulder X Z Y R t (oddGap m true), shoulder B A C D s]

def strip (m : Nat) (rev : Bool) (l r : Fin 3) (s t : Bool) (f : Frame) : Disk :=
  (unlabelledStrip m rev l r s t).map (Item.rename f)

/-- All the permitted cyclic lists of incidences at one node. -/
inductive ValidDisk (xs : Disk) : Prop
  | retained4 {x a b c d : Letter} (neighbors : Four x a b c d)
      (order : turn xs (kept4 x a b c d))
  | retained3 {x a b c d : Letter} {j : Fin 3} (neighbors : Four x a b c d)
      (different : separated a b c d j)
      (order : turn xs (kept3 x a b c d j))
  | one {a b c : Letter} {i j k : Fin 3} (distinct : triple a b c)
      (order : turn xs (triangle a b c i j k))
  | three {a b c x y z : Letter} {i j k : Fin 3}
      (distinct : triple a b c) (ox : opposite x b) (oy : opposite y c) (oz : opposite z a)
      (order : turn xs (claw a b c x y z i j k))
  | four {a b c d x y z w : Letter} {i j k h : Fin 3}
      (distinct : triple a b x) (ac : opposite a c) (bd : opposite b d)
      (xy : opposite x y) (zx : z = x) (wy : w = y)
      (order : turn xs (square a b c d x y z w i j k h))
  | path {m : Nat} {rev : Bool} {l r : Fin 3} {s t : Bool} {f : Frame}
      (size : 2 ≤ m) (order : turn xs (strip m rev l r s t f))

structure Model {P : Type} (M : Incidence P) (item : P → Item) : Prop where
  euler : M.Euler
  nodes : ∀ q ∈ M.nodes, ValidDisk (q.map item)
  links : ∀ a, Compatible (item a) (item (M.mate a))
  bounded : ∀ u ∈ M.bounded, Boundary M item u

end Negami.Physical
