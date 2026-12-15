import WeightGraph
import Nodes

/-!
Translate the boundary geometry into the input of the six-mode theorem.
No radius bound on faces and no choice of the starting corner is assumed.
-/

namespace Negami.Weights

open List Words

namespace Placement

variable {P : Type} {T : Catalog} {M : Incidence P} (R : Placement T M)
  (B : Table) {a : P} {ps : List P}

theorem marks (ps : List P) :
    (R.walk B ps).flatMap Ordinary.marked = ps.flatMap R.markedAt := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    change (Corner.inFrame (R.frame a) (R.corner a)).actual ++
      (R.walk B ps).flatMap Ordinary.marked = R.markedAt a ++ ps.flatMap R.markedAt
    rw [Corner.actual_inFrame, ih]
    rfl

theorem letters (ps : List P) :
    (R.walk B ps).flatMap Ordinary.original = ps.flatMap R.wordAt := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    change R.wordAt a ++ (R.walk B ps).flatMap Ordinary.original =
      R.wordAt a ++ ps.flatMap R.wordAt
    rw [ih]

theorem angle_spare (h : R.bare a) : (R.angleArc B a).label.spare = true := by
  change ((T.port (R.kind a) == .b) || (T.port (R.kind a) == .s)) = true
  rcases h with left | right
  · rw [left]; rfl
  · rw [right]; rfl

theorem angle_rim (h : R.rim a) : (R.angleArc B a).label.rim = true := by
  change ((T.port (R.kind a) == .d) && (T.port (T.next (R.kind a)) == .d)) = true
  rw [← R.successor, h.1, h.2]
  rfl

theorem unmarked (geom : R.Geometry ps) (empty : ps.flatMap R.markedAt = []) :
    Ordinary.EmptyGeometry Prod.snd (R.walk B ps) := by
  obtain ⟨win, kind⟩ := geom.empty empty
  refine ⟨by rw [R.letters]; exact win, ?_⟩
  rcases kind with ⟨a, ha, h⟩ | ⟨rim, long⟩
  · exact Or.inl ⟨R.angleArc B a, mem_flatMap.mpr ⟨a, ha, mem_cons_self⟩,
        rfl, R.angle_spare B h⟩
  · refine Or.inr ⟨?_, by rw [R.letters]; exact long⟩
    intro e he pre
    obtain ⟨a, ha, rfl | rfl⟩ := R.steps B he
    · exact R.angle_rim B (rim a ha)
    · cases pre

variable {B}

theorem input (good : B.Layout T) (path : Chain (M.mate ∘ M.rot) a ps a)
    (geom : R.Geometry ps) :
    ∃ marks : List (Nat × Letter), Ordinary.Input Prod.snd B.prices (B.graph T)
      (R.walk B ps) (R.pre B a) marks Prod.fst Prod.snd := by
  obtain ⟨marks, emits, stars, nc⟩ := geom.partition
  exact ⟨marks, R.outline good path, (R.marks B ps).trans emits, stars, nc,
    fun empty => R.unmarked B geom (by rw [emits, empty, map_nil])⟩

theorem inside (good : B.Layout T) (success : B.faceCheck T = true)
    (hu : ps ∈ M.bounded) (geom : R.Geometry ps) :
    2 * D ≤ M.faceMass (R.angle B) (R.side B) ps := by
  obtain ⟨a, path⟩ := (M.boundaries ps (mem_cons_of_mem _ hu)).closed
  obtain ⟨marks, input⟩ := R.input good path geom
  rw [← R.cost]
  exact Ordinary.bounded_face input (k := Search.paper) (p := fun _ => 0) success

theorem outside (good : B.Layout T) (success : B.faceCheck T = true) :
    0 ≤ M.faceMass (R.angle B) (R.side B) M.outer := by
  obtain ⟨a, path⟩ := (M.boundaries M.outer mem_cons_self).closed
  rw [← R.cost]
  exact Ordinary.exterior (R.route B path) (R.recorded good _)
    (k := Search.paper) (p := fun _ => 0) (post := Prod.snd) success

end Placement

def Table.check (B : Table) (T : Catalog) (seeds : List Nat) : Bool :=
  B.layout T && B.linkCheck T && B.nodeCheck T seeds && B.faceCheck T

variable {P : Type} {T : Catalog} {B : Table} {seeds : List Nat} {M : Incidence P}

theorem ruled_out (R : Placement T M) (euler : M.Euler)
    (geometry : ∀ u ∈ M.bounded, R.Geometry u)
    (good : B.Layout T) (prices : B.Paid T) (cover : Covers T seeds)
    (tested : B.Tested T seeds) (faces : B.faceCheck T = true) : False :=
  M.impossible euler (R.angle B) (R.port B) (R.side B) (R.both good prices)
    (R.node_bound good cover tested) (R.outside good faces)
    (fun u hu => R.inside good faces hu (geometry u hu))

/-- A single Boolean success rules out all these planar placements. -/
theorem impossible (R : Placement T M) (euler : M.Euler)
    (geometry : ∀ u ∈ M.bounded, R.Geometry u)
    (success : B.check T seeds = true) : False := by
  simp only [Table.check, Bool.and_eq_true, Table.layout_iff, Table.linkCheck_iff,
    Table.nodeCheck_iff] at success
  obtain ⟨⟨⟨good, prices⟩, cover, tested⟩, faces⟩ := success
  exact ruled_out R euler geometry good prices cover tested faces

end Negami.Weights
