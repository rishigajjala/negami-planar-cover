import Choices
import SearchRaw

/-!
An explicit interface from the unmasked graph to the finite search.
The label carried through the search excludes `extra`. Its data consist
of a user label (for example the arc number), the change of frame,
the local marks from the table, and z. Links have no marked letters.
-/

namespace Negami.Words

open List

instance : DecidableEq Frame := fun p q =>
  if h : ∀ x, p.f x = q.f x then isTrue (Frame.ext h)
  else isFalse (fun he => h (by rw [he]; exact fun _ => rfl))

namespace Bridge

variable {V L : Type} {es xs ys : List (Arc V L)} {e : Arc V L}
    {A B : Mask} {n : Nat} {cs : List Corner}

def finite (c : Corner) : Corner := { c with extra := 0 }

theorem pairTest_finite (cs : List Corner) : pairTest (cs.map finite) = pairTest cs := by
  have fixed : (cs.map finite).flatMap Corner.fixed = cs.flatMap Corner.fixed := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [map_cons, flatMap_cons, flatMap_cons, ih]
      rfl
  have hits (x y : Letter) : Hits (cs.map finite) x y ↔ Hits cs x y := by
    constructor
    · intro h c hc
      exact h (finite c) (mem_map.mpr ⟨c, hc, rfl⟩)
    · intro h c hc
      obtain ⟨d, hd, rfl⟩ := mem_map.mp hc
      exact h d hd
  rw [Bool.eq_iff_iff, pairTest_iff, pairTest_iff]
  simp only [HitBound, hits, baseCount, visible, fixed]

structure Entry (L : Type) where
  tag : L
  change : Frame
  marks : Word
  z : Nat

def Entry.word (a : Entry L) : Corner := ⟨a.marks, a.z, 0⟩

def entry (e : Arc V L) : Entry L :=
  ⟨e.label, e.change, e.corner.marks, e.corner.z⟩

def frames : Search.Frames Frame (Entry L) :=
  ⟨Frame.one, fun p a => p.mul a.change⟩

def emit (a : Entry L × Frame) : Corner := Corner.inFrame a.2 a.1.word

def accept (trail : Search.Trail Frame (Entry L)) : Bool := pairTest (trail.map emit)

theorem finish_entries (p : Frame) (es : List (Arc V L)) :
    frames.finish p (es.map entry) = Arc.finish p es := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => exact ih (p.mul e.change)

theorem read_entries (p : Frame) (es : List (Arc V L)) :
    (frames.read p (es.map entry)).map emit = (Arc.trace p es).map finite := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [map_cons, Search.Frames.read, map_cons, Arc.trace, map_cons, ih]
    rfl

theorem accept_entries (p : Frame) (es : List (Arc V L)) :
    accept (frames.read p (es.map entry)) = pairTest (Arc.trace p es) := by
  rw [accept, read_entries, pairTest_finite]

/-- Signed price and lower bound on the underlying unmasked arc. -/
structure Costs (V L : Type) where
  price : Arc V L → Int
  lower : Arc V L → Int

abbrev Graph (V L : Type) := Search.Edges V (Entry L)

def Costs.raw (d : Costs V L) (e : Arc V L) : Search.Edge V (Entry L) :=
  ⟨e.src.vertex, e.dst.vertex, entry e, d.price e, d.lower e⟩

/-- The unmasked graph must contain the projected arc at its actual
price. The function `post` is true at the source of a link. -/
def Recorded (d : Costs V L) (post : V → Bool) (G : Graph V L) (es : List (Arc V L)) : Prop :=
  ∀ e ∈ es, d.raw e ∈ G ∧ (post e.src.vertex = true → e.corner.fixed = [])

def refined (a : Search.Edge V (Entry L)) (U M : Mask) :
    Search.Edge (V × Mask) (Entry L) :=
  ⟨(a.src, U), (a.dst, M), a.label, a.price, a.lower⟩

def options (post : V → Bool) (a : Search.Edge V (Entry L)) (n : Nat) : List (Mask × Mask) :=
  if post a.src then
    if n = 0 then allMasks.map fun U => (U, U) else []
  else choices a.label.word.fixed n

/-- Ordinary transitions when n = 0, closing transitions when n = 1.
The second mask of a local option is transported by the inverse change. -/
def expand (post : V → Bool) (G : Graph V L) (n : Nat) : Graph (V × Mask) L :=
  G.flatMap fun a => (options post a n).map fun p =>
    refined a p.1 (a.label.change.inv.mask p.2)

variable {post : V → Bool} {G : Graph V L} {d : Costs V L}

theorem move_mem (known : d.raw e ∈ G) (link : post e.src.vertex = true → e.corner.fixed = [])
    (move : e.Move A B n) : refined (d.raw e) A B ∈ expand post G n := by
  obtain ⟨M, st, rfl⟩ := move
  refine mem_flatMap.mpr ⟨d.raw e, known, mem_map.mpr ⟨(A, M), ?_, rfl⟩⟩
  unfold options
  split
  · next h =>
    rw [link h] at st
    obtain ⟨rfl, rfl⟩ := st.empty
    rw [ite_eq_left rfl]
    exact mem_map.mpr ⟨M, mem_allMasks M, rfl⟩
  · exact st.mem_choices

theorem expand_prices {k : Search.Scale} {p : V → Int}
    (ok : Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true) (n : Nat) :
    Search.Prices k (fun x => post x.1)
      ((expand post G n).map (Search.Edge.reduce (fun x => p x.1))) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  obtain ⟨e, he, h⟩ := mem_flatMap.mp hb
  obtain ⟨pair, _, rfl⟩ := mem_map.mp h
  exact (Search.priceCheck_iff.mp ok) (e.reduce p) (mem_map.mpr ⟨e, he, rfl⟩)

end Bridge

end Negami.Words
