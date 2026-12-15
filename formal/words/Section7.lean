import Routes
import HitPairs

/-!
Theorem `section7` supplies the path required by the mode with two
selected intervals. Its hypotheses describe a circular list of arc
occurrences, their locally checked mark tables, and the partition of
the *actual* marked word. No choice of intervals, masks, counts,
starting boundary, or ordered-pair witnesses is assumed.
-/

namespace Negami.Words

open List

variable {V L : Type} {s t : Site V} {e : Arc V L}
    {es xs ys : List (Arc V L)} {A B D : Mask} {i j k : Nat}
    {u v w : V}

/-- A path in layers zero to two. The bound is on the source layer,
so a path ending at layer two must end immediately after a close. -/
inductive Layered : V → Mask → Nat → List (Arc V L) → V → Mask → Nat → Prop
  | nil (v : V) (M : Mask) (i : Nat) : Layered v M i [] v M i
  | cons {e : Arc V L} {es : List (Arc V L)} {A B D : Mask} {i j n : Nat} {w : V}
      (openLayer : i < 2) (move : e.Move A B n)
      (tail : Layered e.dst.vertex B (i + n) es w D j) :
      Layered e.src.vertex A i (e :: es) w D j

theorem Layered.append (p : Layered u A i xs v B j) (q : Layered v B j ys w D k) :
    Layered u A i (xs ++ ys) w D k := by
  induction p with
  | nil => exact q
  | cons hl h _ ih => exact .cons hl h (ih q)

/-- A prescribed endpoint is the target of a closing move. The witness
is the actual last occurrence, even if the vertex was visited earlier. -/
def EndsAfterClose (es : List (Arc V L)) (v : V) (B : Mask) : Prop :=
  ∃ xs e A, es = xs ++ [e] ∧ e.dst.vertex = v ∧ e.Move A B 1

theorem EndsAfterClose.prepend (h : EndsAfterClose ys v B) (xs : List (Arc V L)) :
    EndsAfterClose (xs ++ ys) v B := by
  obtain ⟨rest, e, A, rfl, dst, move⟩ := h
  exact ⟨xs ++ rest, e, A, (append_assoc ..).symm, dst, move⟩

theorem MaskRun.ordinary (r : MaskRun Arc.common A es B 0)
    (route : Route s es t) (hi : i < 2) :
    Layered s.vertex (s.frame.inv.mask A) i es t.vertex (t.frame.inv.mask B) i := by
  induction es generalizing s A with
  | nil =>
    cases r
    cases route
    exact .nil _ _ _
  | cons e es ih =>
    cases route with
    | cons tail =>
      generalize he : 0 = n at r
      cases r with
      | @cons _ _ M j _ _ k st rest =>
        have hj : j = 0 := by omega
        have hk : k = 0 := by omega
        subst j k
        exact .cons hi (Arc.move st) (ih rest tail)

theorem Route.empty (r : Route s ([] : List (Arc V L)) t) : s = t := by
  cases r
  rfl

/-- Use local masks at every vertex. Only the last move changes layer. -/
theorem Segment.localize (seg : Segment Arc.common A es B) (route : Route s es t)
    (hi : i < 2) :
    Layered s.vertex (s.frame.inv.mask A) i es t.vertex (t.frame.inv.mask B) (i + 1) ∧
      EndsAfterClose es t.vertex (t.frame.inv.mask B) := by
  cases seg with
  | close ordinary last =>
    rename_i M xs e
    obtain ⟨b, left, right⟩ := route.split
    cases right with
    | cons tail =>
      have same := Route.empty tail
      subst t
      have move := Arc.move last
      refine ⟨(ordinary.ordinary left hi).append ?_, xs, e, e.src.frame.inv.mask M,
        rfl, rfl, move⟩
      exact .cons hi move (.nil _ _ _)

theorem CheckedList.perm {cs ds : List Corner} (h : CheckedList cs) (p : cs ~ ds) :
    CheckedList ds := fun c hc => h c (p.symm.subset hc)

theorem Equation.perm {cs ds : List Corner} (h : Equation cs) (p : cs ~ ds) :
    Equation ds := by
  obtain ⟨q, hq⟩ := equation_iff.mp h
  exact equation_iff.mpr ⟨q, fun i => ((p.flatMap_right Corner.actual).count_eq i).symm.trans (hq i)⟩

/-- Input conditions on a single circular list. The partition is on
occurrences and its labels are in the common ambient frame. -/
structure Face (es : List (Arc V L)) (s : Site V) {α β : Type} [DecidableEq β]
    (marks : List α) (group : α → β) (label : α → Letter) : Prop where
  route : Route s es s
  checked : ∀ e ∈ es, e.corner.Checked
  emits : (es.map Arc.common).flatMap Corner.actual = marks.map label
  noncrossing : Noncrossing group marks
  stars : Stars group label marks
  many : ∃ x ∈ marks, ∃ y ∈ marks, group x ≠ group y

variable {α β : Type} [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}

theorem Face.checked_common (h : Face es s marks group label) :
    CheckedList (es.map Arc.common) := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := mem_map.mp hc
  exact (h.checked e he).inFrame e.src.frame

theorem Face.run (h : Face es s marks group label) :
    ∃ A, MaskRun Arc.common A es A 2 := by
  obtain ⟨w, good, run⟩ := two_closes h.noncrossing h.stars h.many
  rw [← h.emits] at run
  exact ⟨bits w, run.run good h.checked_common⟩

/-- Balance and the hitting-pair test hold after rerooting at any incidence
and initializing the accumulated frame to the identity there. -/
theorem Face.tests (h : Face es s marks group label) (p : es ~ xs) (r : Route t xs t) :
    Equation (Arc.trace Frame.one xs) ∧ pairTest (Arc.trace Frame.one xs) = true := by
  rw [r.trace_one]
  have perm := p.map Arc.common
  have eq := equation_iff.mpr (show Balanced ((es.map Arc.common).flatMap Corner.actual) by
    rw [h.emits]; exact h.stars.balanced)
  have rotated := (eq.perm perm).inFrame t.frame.inv
  have checks := (h.checked_common.perm perm).inFrame t.frame.inv
  exact ⟨rotated, pairTest_iff.mpr (rotated.hit_bound checks)⟩

/-- A cut after one close gives the two segments used by the distance
bounds. The two segments meet at their actual intermediate site. -/
theorem Face.segments (h : Face es s marks group label) :
    ∃ xs ys zs a b A B, es = xs ++ (ys ++ zs) ∧
      Route a ys b ∧ Route b (zs ++ xs) a ∧
      Segment Arc.common A ys B ∧ Segment Arc.common B (zs ++ xs) A := by
  obtain ⟨_, run⟩ := h.run
  obtain ⟨xs, ys, zs, A, B, he, first, second⟩ := run.segments
  have route := h.route
  rw [he] at route
  obtain ⟨a, start, rest⟩ := route.split
  obtain ⟨b, middle, finalRoute⟩ := rest.split
  exact ⟨xs, ys, zs, a, b, A, B, he, middle, finalRoute.append start, first, second⟩

/-- All the word and frame conditions for an identity return in the
two-close mode. The first two fields use local masks, whereas the last
two use the letters emitted along the search starting in frame one. -/
structure Candidate (es : List (Arc V L)) (v : V) (M : Mask) : Prop where
  path : Layered v M 0 es v M 2
  endpoint : EndsAfterClose es v M
  identity : Arc.finish Frame.one es = Frame.one
  counts : Equation (Arc.trace Frame.one es)
  tests : pairTest (Arc.trace Frame.one es) = true

/-- Section 7. The path is exactly a rotation of the original list of
arc occurrences, including all links, labels and extension parameters. -/
theorem section7 (h : Face es s marks group label) :
    ∃ xs ys v M, es = xs ++ ys ∧ Candidate (ys ++ xs) v M := by
  obtain ⟨xs, ys, zs, a, b, A, B, he, r₁, r₂, seg₁, seg₂⟩ := h.segments
  obtain ⟨first, _⟩ := seg₁.localize r₁ (show 0 < 2 by decide)
  obtain ⟨second, finish⟩ := seg₂.localize r₂ (show 1 < 2 by decide)
  refine ⟨xs, ys ++ zs, a.vertex, a.frame.inv.mask A, he, ?_⟩
  rw [append_assoc]
  have cycle := r₁.append r₂
  have p : es ~ ys ++ (zs ++ xs) := by
    rw [he, ← append_assoc ys]
    exact perm_append_comm
  obtain ⟨eq, tests⟩ := h.tests p cycle
  exact ⟨first.append second, finish.prepend ys, cycle.identity, eq, tests⟩

end Negami.Words
