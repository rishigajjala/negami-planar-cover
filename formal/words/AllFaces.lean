import OrdinaryFaces

/-!
Combining all six modes with the common potential test. For a bounded
face, the only assumptions beyond the finite input and the raw route
are the partition and the geometric assertions of Section 3.3. The
classification into zero, one or several apexes is derived here.
-/

namespace Negami.Words.Ordinary

open List Bridge

variable {V L α β : Type} [DecidableEq V] [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}
    {s t : Site V} {es : List (Piece V L)} {post : V → Bool}
    {G : Network V L} {d : Prices V L} {k : Search.Scale} {p : V → Int}

/-- One top-level Boolean test. The multi-apex check already includes
the period, axis and price checks that are common to all six modes. -/
def allChecks (k : Search.Scale) (post : V → Bool) (G : Network V L) (p : V → Int) : Bool :=
  Bridge.check k post G p && extraChecks post G && tests k post G p

theorem allChecks_iff :
    allChecks k post G p = true ↔
      Bridge.check k post G p = true ∧ Verified k post G p := by
  rw [allChecks, Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨check, extra⟩, passes⟩
    obtain ⟨table, direct⟩ := (Bool.and_eq_true _ _).mp check
    exact ⟨check, table, extra, (direct_iff.mp direct).1, passes⟩
  · exact fun ⟨check, v⟩ => ⟨⟨check, v.extraOK⟩, v.passes⟩

/-- The geometric input on an empty surviving bounded face. -/
structure EmptyGeometry (post : V → Bool) (es : List (Piece V L)) : Prop where
  window : Window (es.flatMap original)
  kind : (∃ e ∈ es, post e.src.vertex = false ∧ e.label.spare = true) ∨
    ((∀ e ∈ es, post e.src.vertex = false → e.label.rim = true) ∧
      5 ≤ (es.flatMap original).length)

/-- The original signed occurrence list and the geometric assertions
needed at a bounded face. No mode or choice of initial port is given. -/
structure Input (post : V → Bool) (d : Prices V L) (G : Network V L)
    (es : List (Piece V L)) (s : Site V)
    {α β : Type} [DecidableEq β] (marks : List α) (group : α → β) (label : α → Letter) :
    Prop where
  route : Outline d G es s
  emits : es.flatMap marked = marks.map label
  stars : Stars group label marks
  noncrossing : Noncrossing group marks
  empty : marks = [] → EmptyGeometry post es

theorem one_group {marks : List α} (stars : Stars group label marks) (ne : marks ≠ [])
    (single : ¬∃ x ∈ marks, ∃ y ∈ marks, group x ≠ group y) : Perfect (marks.map label) := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_nil marks ne
  have all : fiber group (group x) marks = marks := by
    apply filter_eq_self.mpr
    intro y hy
    exact decide_eq_true (Decidable.by_contra (fun h => single ⟨y, hy, x, hx, h⟩))
  have perfect := stars x hx
  rwa [all] at perfect

/-- All bounded faces satisfying the listed geometric input receive
at least the cap, provided the Boolean validation succeeds. -/
theorem bounded_face (input : Input post d G es s marks group label)
    (valid : allChecks k post G p = true) : k.cap ≤ Search.cost (es.map d.raw) := by
  obtain ⟨check, verified⟩ := allChecks_iff.mp valid
  by_cases empty : marks = []
  · obtain ⟨window, kind⟩ := input.empty empty
    have unmarked : es.flatMap marked = [] := by rw [input.emits, empty, map_nil]
    rcases kind with port | ⟨rim, long⟩
    · exact bare_bound verified input.route unmarked window.four port
    · exact rim_bound verified input.route unmarked rim window long
  by_cases many : ∃ x ∈ marks, ∃ y ∈ marks, group x ≠ group y
  · have emitted : (es.map Arc.common).flatMap Corner.actual = marks.map label := by
      rw [flatMap_map]
      exact input.emits
    have proj : Projection d G es s marks group label :=
      ⟨input.route.route, input.route.recorded, input.route.allowed, emitted,
        input.noncrossing, input.stars, many⟩
    exact face_bound proj check
  · have one := one_group input.stars empty many
    rw [← input.emits] at one
    exact one_bound verified input.route one

omit [DecidableEq V] in
theorem original_walk (route : Route s es t) (known : ∀ a ∈ es, d.raw a ∈ G) :
    Search.Walk G s.vertex t.vertex (es.map d.raw) := by
  induction route with
  | nil => exact .nil _
  | @cons e es t _ ih =>
    exact .cons (known e mem_cons_self) (ih (fun a ha => known a (mem_cons_of_mem e ha)))

/-- The exterior requires no conditions on the letters or partition. -/
theorem exterior (route : Route s es s) (known : ∀ a ∈ es, d.raw a ∈ G)
    (valid : allChecks k post G p = true) : 0 ≤ Search.cost (es.map d.raw) :=
  Search.exterior_nonneg (original_walk route known) p
    (Search.priceCheck_iff.mp (allChecks_iff.mp valid).2.priced)

end Negami.Words.Ordinary
