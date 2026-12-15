import NodeWalks

/-! Check one or more representatives per rotation orbit. A representative
must occur on the node, even when the type period is less than the degree. -/

namespace Negami.Weights

open List

abbrev Covers (T : Catalog) (seeds : List Nat) : Prop :=
  ∀ i ∈ T.roots, ∃ j ∈ T.orbit i (T.degree i), j ∈ seeds

namespace Table

variable (B : Table) (T : Catalog) (seeds : List Nat)

abbrev Tested : Prop :=
  ∀ i ∈ seeds, ∀ z ∈ T.phases i, ∀ x ∈ B.starts i, B.returns T z i x = true

def nodeCheck : Bool := decide (Covers T seeds ∧ B.Tested T seeds)

theorem nodeCheck_iff :
    B.nodeCheck T seeds = true ↔ Covers T seeds ∧ B.Tested T seeds := decide_eq_true_iff

end Table

variable {P : Type} {ps : List P} {a b : P}

theorem Chain.starts {step : P → P} (path : Chain step a ps b) (ne : ps ≠ []) :
    a ∈ ps := by
  cases path with
  | nil => exact False.elim (ne rfl)
  | cons => exact mem_cons_self

namespace Placement

variable {T : Catalog} {B : Table} {M : Incidence P} (R : Placement T M)
  {seeds : List Nat}

theorem kinds (path : Chain M.rot a ps b) :
    ps.map R.kind = T.orbit (R.kind a) ps.length := by
  induction path with
  | nil => rfl
  | cons _ ih => rw [map_cons, ih, R.successor, length_cons, Catalog.orbit]

theorem representative (good : B.Layout T) (cover : Covers T seeds) (hq : ps ∈ M.nodes) :
    ∃ a ∈ ps, R.kind a ∈ seeds := by
  have cycle := M.rotations ps hq
  obtain ⟨a, path⟩ := cycle.closed
  obtain ⟨i, hi, seed⟩ := cover _ (R.rooted good a)
  rw [R.degree ps hq a (path.starts cycle.nonempty), ← R.kinds path] at hi
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hi
  exact ⟨b, hb, seed⟩

theorem passage (good : B.Layout T) (path : Chain M.rot a ps b) :
    B.Passage T (R.z a) (R.kind a) (R.color B a) ps.length (R.color B b)
      (M.nodeMass (R.angle B) (R.port B) ps) := by
  induction path with
  | nil => exact .nil _ _
  | @cons a b ps _ ih =>
    rw [R.successor, R.common] at ih
    exact .cons (R.colors_mem good a) ih

/-- The finite maximum at a chosen representative bounds the actual
sum of the selected colors, with one phase around the whole node. -/
theorem node_bound (good : B.Layout T) (cover : Covers T seeds)
    (tested : B.Tested T seeds) :
    ∀ q ∈ M.nodes, M.nodeMass (R.angle B) (R.port B) q ≤ limit q.length := by
  intro q hq
  obtain ⟨a, ha, seed⟩ := R.representative good cover hq
  obtain ⟨ps, perm, path⟩ := (M.rotations q hq).root ha
  have bound := tested _ seed _ (R.phase a) _ (R.start_mem good a)
  rw [Table.returns_iff, R.degree q hq a ha, perm.length_eq] at bound
  have actual := bound _ (R.passage good path)
  unfold Incidence.nodeMass at actual ⊢
  rw [total_perm perm, perm.length_eq]
  exact actual

end Placement

end Negami.Weights
