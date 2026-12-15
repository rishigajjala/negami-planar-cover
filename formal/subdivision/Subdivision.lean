import Graph

/-!
Finite subdivisions by insertion of degree-two vertices. The embedding
of the old vertices allows arbitrary names for the vertices after a
step. An edge can be split any finite number of times, including
edges created by previous steps.
-/

namespace Negami.Graph

variable {V W : Type}

/-- Insert one fresh point on an undirected edge. The old vertices
retain their adjacencies except for the selected edge. The point is
adjacent precisely to its two endpoints. -/
structure SplitEdge (G : Graph V) (H : Graph W) where
  edge : G.Dart
  embed : V → W
  inj : ∀ x y, embed x = embed y → x = y
  point : W
  fresh : ∀ x, embed x ≠ point
  onto : ∀ y, y = point ∨ ∃ x, embed x = y
  old_adj : ∀ x y, H.adj (embed x) (embed y) ↔
    G.adj x y ∧ (x,y) ≠ edge.val ∧ (x,y) ≠ (G.flip edge).val
  new_adj : ∀ x, H.adj point (embed x) ↔ x = edge.val.1 ∨ x = edge.val.2

/-- A finite sequence of edge subdivisions, allowing the empty sequence. -/
inductive Subdivision (G : Graph V) : {W : Type} → Graph W → Prop where
  | refl : Subdivision G G
  | step {W U : Type} {H : Graph W} {K : Graph U} (prev : Subdivision G H)
      (split : H.SplitEdge K) : Subdivision G K

theorem Subdivision.trans {U : Type} {G : Graph V} {H : Graph W} {K : Graph U}
    (a : G.Subdivision H) (b : H.Subdivision K) : G.Subdivision K := by
  induction b with
  | refl => exact a
  | step _ s ih => exact .step ih s

end Negami.Graph
