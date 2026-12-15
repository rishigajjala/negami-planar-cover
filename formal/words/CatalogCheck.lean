import DirectCheck

/-!
Finite checks of the table properties used in Section 7. The actual
number of extra periods is deliberately absent from the table. Its
only restriction here is that a positive number requires the extension
flag on the projected entry.
-/

namespace Negami.Words.Bridge

open List

/-- Test all positions of a finite word. Only offsets three and one
or two matter. Using Fin indices makes the finite ranges explicit. -/
def regular (w : Word) : Bool :=
  decide (∀ i j : Fin w.length,
    (i.val + 3 = j.val → w[i.val] = w[j.val]) ∧
    (i.val < j.val → j.val < i.val + 3 → axis w[i.val] ≠ axis w[j.val]))

theorem regular_iff {w : Word} : regular w = true ↔ Periodic w ∧ Spaced w := by
  rw [regular, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun i hi j hj => (h ⟨i,hi⟩ ⟨j,hj⟩).1,
      fun i hi j hj => (h ⟨i,hi⟩ ⟨j,hj⟩).2⟩,
    fun ⟨per, sep⟩ i j =>
      ⟨per i.val i.isLt j.val j.isLt, sep i.val i.isLt j.val j.isLt⟩⟩

variable {V L α β : Type} [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}
    {s : Site V} {es : List (Arc V L)} {e : Arc V L}
    {post : V → Bool} {G : Graph V L} {d : Costs V L}

/-- The minimum local table conditions used by the mask proof. -/
def table (post : V → Bool) (G : Graph V L) : Bool :=
  G.all fun a =>
    decide ((3 ≤ a.label.z → 3 ≤ a.label.marks.length) ∧
      (post a.src = true → a.label.word.fixed = [])) &&
    regular a.label.word.fixed

theorem checked_entry (ok : table post G = true) (known : d.raw e ∈ G)
    (allowed : e.corner.extra ≠ 0 → 3 ≤ e.corner.z) :
    e.corner.Checked ∧ (post e.src.vertex = true → e.corner.fixed = []) := by
  obtain ⟨flags, word⟩ := (Bool.and_eq_true _ _).mp (all_eq_true.mp ok _ known)
  obtain ⟨size, link⟩ := of_decide_eq_true flags
  obtain ⟨period, axes⟩ := regular_iff.mp word
  exact ⟨⟨size, allowed, period, axes⟩, link⟩

/-- What must come from the face in the geometric construction.
Arc records are unmasked. The partition concerns exactly the actual
emitted marks. There is no premise on the shape of a finite mask path. -/
structure Projection (d : Costs V L) (G : Graph V L) (es : List (Arc V L)) (s : Site V)
    {α β : Type} [DecidableEq β] (marks : List α) (group : α → β)
    (label : α → Letter) : Prop where
  route : Route s es s
  recorded : ∀ e ∈ es, d.raw e ∈ G
  allowed : ∀ e ∈ es, e.corner.extra ≠ 0 → 3 ≤ e.corner.z
  emits : (es.map Arc.common).flatMap Corner.actual = marks.map label
  noncrossing : Noncrossing group marks
  stars : Stars group label marks
  many : ∃ x ∈ marks, ∃ y ∈ marks, group x ≠ group y

theorem Projection.checked (proj : Projection d G es s marks group label)
    (ok : table post G = true) :
    Face es s marks group label ∧ Recorded d post G es := by
  have localChecks (e) (he : e ∈ es) :=
    checked_entry ok (proj.recorded e he) (proj.allowed e he)
  exact ⟨⟨proj.route, fun e he => (localChecks e he).1, proj.emits, proj.noncrossing,
    proj.stars, proj.many⟩, fun e he => ⟨proj.recorded e he, (localChecks e he).2⟩⟩

variable [DecidableEq V] {k : Search.Scale} {p : V → Int}

/-- Check the finite mark tables, the price potential and the
two-segment search, starting from unmasked data only. -/
def check (k : Search.Scale) (post : V → Bool) (G : Graph V L) (p : V → Int) : Bool :=
  table post G && direct k post G p

/-- The combined conditional theorem. A geometric projection plus a
successful finite check implies the required signed face inequality. -/
theorem face_bound (proj : Projection d G es s marks group label)
    (valid : check k post G p = true) : k.cap ≤ Search.cost (es.map d.raw) := by
  obtain ⟨tables, prices⟩ := (Bool.and_eq_true _ _).mp valid
  obtain ⟨face, record⟩ := proj.checked tables
  exact direct_bound face record prices

end Negami.Words.Bridge
