import Tables

/-!
Inputs from the geometric part of the argument. These concern only
occurrences at the original boundary, before any color is assigned.
-/

namespace Negami.Weights.Placement

open Words

variable {P : Type} {T : Catalog} {M : Incidence P} (R : Placement T M)

/-- The local marks, before transport into the original labels. -/
def corner (a : P) : Corner :=
  ⟨T.marks (R.kind a) (R.variant a), R.variant a, R.extra a⟩

def markedAt (a : P) : Word := (R.corner a).actual.map (R.frame a).f

def wordAt (a : P) : Word :=
  (T.word (R.kind a) (R.variant a)).map (R.frame a).f

def bare (a : P) : Prop := T.port (R.kind a) = .b ∨ T.port (R.kind a) = .s

def rim (a : P) : Prop :=
  T.port (R.kind a) = .d ∧ T.port (R.kind (M.rot a)) = .d

/-- A natural number names an apex. Repetitions in the occurrence list
are allowed by the representation. The star and noncrossing conditions
are on the full marks, including all additional periods. -/
structure Geometry (ps : List P) : Prop where
  partition : ∃ marks : List (Nat × Letter), ps.flatMap R.markedAt = marks.map Prod.snd ∧
    Stars Prod.fst Prod.snd marks ∧ Noncrossing Prod.fst marks
  empty : ps.flatMap R.markedAt = [] →
    Ordinary.Window (ps.flatMap R.wordAt) ∧
    ((∃ a ∈ ps, R.bare a) ∨ ((∀ a ∈ ps, R.rim a) ∧ 5 ≤ (ps.flatMap R.wordAt).length))

end Negami.Weights.Placement
