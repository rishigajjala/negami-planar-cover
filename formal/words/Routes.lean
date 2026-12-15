import Frames
import Runs

/-!
Framed arcs include arbitrary vertex and label types. An occurrence has
a frame at each end. Its change takes the target's local coordinates to
the source's. At the start of the final search, the cumulative change
is the identity even when the ambient starting frame is not.
-/

namespace Negami.Words

open List

structure Site (V : Type) where
  vertex : V
  frame : Frame

structure Arc (V L : Type) where
  src : Site V
  dst : Site V
  label : L
  corner : Corner

variable {V L : Type} {s t b : Site V} {e : Arc V L}
    {es xs ys : List (Arc V L)} {A B U : Mask} {n : Nat}

namespace Arc

def change (e : Arc V L) : Frame := e.src.frame.inv.mul e.dst.frame

def common (e : Arc V L) : Corner := Corner.inFrame e.src.frame e.corner

/-- Local corner update followed by the inverse change of frame. -/
def Move (e : Arc V L) (A B : Mask) (n : Nat) : Prop :=
  ∃ M, Step A e.corner.fixed M n ∧ B = e.change.inv.mask M

theorem move (h : Step A e.common.fixed B n) :
    e.Move (e.src.frame.inv.mask A) (e.dst.frame.inv.mask B) n := by
  refine ⟨e.src.frame.inv.mask B, ?_, ?_⟩
  · have st := h.inFrame e.src.frame.inv
    rw [← Corner.fixed_inFrame, common, ← Corner.mul_inFrame,
      Frame.inv_mul, Corner.one_inFrame] at st
    exact st
  · rw [← Frame.mask_mul, change, Frame.mul_inverse, Frame.inv_inv, Frame.mul_assoc,
      Frame.mul_inv, Frame.mul_one]

/-- A link has no marks. It performs exactly the required inverse
transport on any run supplied by this construction. -/
def link (s t : Site V) (l : L) : Arc V L := ⟨s, t, l, ⟨[], 0, 0⟩⟩

theorem link_checked (s t : Site V) (l : L) : (link s t l).corner.Checked := by
  constructor
  · change 3 ≤ 0 → _
    omega
  · change 0 ≠ 0 → _
    simp
  · change Periodic []
    simp [Periodic]
  · change Spaced []
    simp [Spaced]

theorem move_link {l : L} (h : (link s t l).Move A B n) :
    n = 0 ∧ B = (link s t l).change.inv.mask A := by
  obtain ⟨M, st, rfl⟩ := h
  change Step A [] M n at st
  obtain ⟨hn, hm⟩ := st.empty
  exact ⟨hn, congrArg _ hm⟩

/-- Accumulate all changes in order, including on links. -/
def finish : Frame → List (Arc V L) → Frame
  | p, [] => p
  | p, e :: es => finish (p.mul e.change) es

/-- The fixed lists and extension flags used by the ordered-pair test.
Read the current corner *before* multiplying by its change. -/
def trace : Frame → List (Arc V L) → List Corner
  | _, [] => []
  | p, e :: es => Corner.inFrame p e.corner :: trace (p.mul e.change) es

end Arc

/-- Successive occurrences have matching vertices and ambient frames. -/
inductive Route : Site V → List (Arc V L) → Site V → Prop
  | nil (s : Site V) : Route s [] s
  | cons {e : Arc V L} {es : List (Arc V L)} {t : Site V}
      (tail : Route e.dst es t) : Route e.src (e :: es) t

namespace Route

theorem append (x : Route s xs b) (y : Route b ys t) : Route s (xs ++ ys) t := by
  induction x with
  | nil => exact y
  | cons _ ih => exact .cons (ih y)

theorem split (r : Route s (xs ++ ys) t) : ∃ b, Route s xs b ∧ Route b ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil s, r⟩
  | cons e xs ih =>
    cases r with
    | cons tail =>
      obtain ⟨b, first, second⟩ := ih tail
      exact ⟨b, .cons first, second⟩

theorem finish (r : Route s es t) (p : Frame) :
    Arc.finish (p.mul s.frame) es = p.mul t.frame := by
  induction r with
  | nil => rfl
  | @cons e es t _ ih =>
    rw [Arc.finish, Arc.change, Frame.mul_assoc, ← Frame.mul_assoc e.src.frame,
      Frame.mul_inv, Frame.one_mul]
    exact ih

theorem identity (r : Route s es s) : Arc.finish Frame.one es = Frame.one := by
  simpa only [Frame.inv_mul] using r.finish s.frame.inv

theorem trace (r : Route s es t) (p : Frame) :
    Arc.trace (p.mul s.frame) es = (es.map Arc.common).map (Corner.inFrame p) := by
  induction r with
  | nil => rfl
  | @cons e es t _ ih =>
    rw [Arc.trace, Arc.change, Frame.mul_assoc, ← Frame.mul_assoc e.src.frame,
      Frame.mul_inv, Frame.one_mul, ih, Corner.mul_inFrame]
    rfl

theorem trace_one (r : Route s es t) :
    Arc.trace Frame.one es = (es.map Arc.common).map (Corner.inFrame s.frame.inv) := by
  simpa only [Frame.inv_mul] using r.trace s.frame.inv

end Route

theorem CheckedList.inFrame {cs : List Corner} (h : CheckedList cs) (p : Frame) :
    CheckedList (cs.map (Corner.inFrame p)) := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := mem_map.mp hd
  exact (h c hc).inFrame p

theorem Equation.inFrame {cs : List Corner} (h : Equation cs) (p : Frame) :
    Equation (cs.map (Corner.inFrame p)) := by
  apply equation_iff.mpr
  have eq : (cs.map (Corner.inFrame p)).flatMap Corner.actual =
      (cs.flatMap Corner.actual).map p.f := by
    clear h
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [map_cons, flatMap_cons, Corner.actual_inFrame, flatMap_cons, map_append]
      rw [ih]
  rw [eq]
  exact p.balanced (equation_iff.mp h)

end Negami.Words
