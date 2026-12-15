import Counts

/-!
A path keeps the original list of arc occurrences, even when two
occurrences have identical corner data. At this stage the masks are in
common coordinates. Cutting immediately after a closing step yields
two segments, each with its close as the very last step.
-/

namespace Negami.Words

open List

variable {α : Type}

/-- The last index counts closing steps. -/
inductive MaskRun (f : α → Corner) : Mask → List α → Mask → Nat → Prop
  | nil (U) : MaskRun f U [] U 0
  | cons {U e V i es W j}
      (step : Step U (f e).fixed V i) (tail : MaskRun f V es W j) :
      MaskRun f U (e :: es) W (i + j)

variable {f : α → Corner} {U V W : Mask} {es xs ys : List α}
    {u v : Word} {i j n : Nat}

theorem Read.run (h : Read u ((es.map f).flatMap Corner.actual) v n) (hu : Good u)
    (hc : CheckedList (es.map f)) : MaskRun f (bits u) es (bits v) n := by
  induction es generalizing u n with
  | nil =>
    cases h
    exact .nil _
  | cons e es ih =>
    rw [map_cons, flatMap_cons] at h
    rw [map_cons] at hc
    obtain ⟨m, i, j, first, rest, rfl⟩ := h.split
    exact .cons (first.fixed hu hc.head) (ih rest (first.good hu) hc.tail)

theorem MaskRun.append (x : MaskRun f U xs V i) (y : MaskRun f V ys W j) :
    MaskRun f U (xs ++ ys) W (i + j) := by
  induction x with
  | nil => simpa using y
  | cons step _ ih =>
    rw [Nat.add_assoc]
    exact .cons step (ih y)

/-- All steps in a segment are ordinary except the last. -/
inductive Segment (f : α → Corner) : Mask → List α → Mask → Prop
  | close {U V W : Mask} {es : List α} {e : α}
      (ordinary : MaskRun f U es V 0) (last : Step V (f e).fixed W 1) :
      Segment f U (es ++ [e]) W

theorem Segment.prepend (a : MaskRun f U xs V 0) (b : Segment f V ys W) :
    Segment f U (xs ++ ys) W := by
  cases b with
  | close ordinary last =>
    rw [← append_assoc]
    exact .close (a.append ordinary) last

theorem MaskRun.first (r : MaskRun f U es V (n + 1)) :
    ∃ xs ys W, es = xs ++ ys ∧ Segment f U xs W ∧ MaskRun f W ys V n := by
  induction es generalizing U with
  | nil => cases r
  | cons e es ih =>
    generalize he : n + 1 = k at r
    cases r with
    | @cons _ _ M i _ _ j step tail =>
      have hle := step.at_most_one
      by_cases hi : i = 0
      · subst i
        have hj : j = n + 1 := by omega
        subst j
        obtain ⟨xs, ys, W, rfl, seg, out⟩ := ih tail
        have single : MaskRun f U [e] M 0 := .cons step (.nil M)
        exact ⟨e :: xs, ys, W, rfl, seg.prepend single, out⟩
      · have hi' : i = 1 := by omega
        have hj : j = n := by omega
        subst i j
        exact ⟨[e], es, M, rfl, .close (.nil U) step, tail⟩

/-- Cut a circular run just after its first close. The new cut has the
same mask at the beginning and at the end. The final step is a close,
so there is no need for an outgoing step on layer two. -/
theorem MaskRun.segments (r : MaskRun f U es U 2) :
    ∃ xs ys zs A B, es = xs ++ (ys ++ zs) ∧
      Segment f A ys B ∧ Segment f B (zs ++ xs) A := by
  obtain ⟨xs, rest, A, rfl, first, tail⟩ := r.first
  obtain ⟨ys, zs, B, rfl, second, finalRun⟩ := tail.first
  exact ⟨xs, ys, zs, A, B, rfl, second, first.prepend finalRun⟩

end Negami.Words
