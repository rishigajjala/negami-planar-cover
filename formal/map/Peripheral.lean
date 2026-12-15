import Incidence
import OrdinaryFaces

/-!
An innermost component after apex deletion.  A dart points out from
its site.  The sector attached to a dart is the one from that dart to
its positive successor.  Consequently the face permutation first
rotates and then reverses the outgoing dart.
-/

namespace Negami

open List Words Weights

structure Peripheral (D : Type) where
  M : Incidence D
  label : D → Letter
  mark : D → Bool
  euler : M.Euler
  degree : ∀ v ∈ M.nodes, v.length = 4
  same : ∀ x, label (M.rot x) = label x
  axis_ne : ∀ x, axis (label x) ≠ axis (label (M.mate x))
  distinct : ∀ v ∈ M.nodes, (v.map (label ∘ M.mate)).Nodup
  one : ∀ v ∈ M.nodes, (v.filter mark).length = 1
  size : ∀ u ∈ M.faces, 3 ≤ u.length
  outside : ∀ i : Letter, i ∈ (M.outer.filter mark).map label
  partition : ∀ u ∈ M.bounded, ∃ stars : List (Nat × Letter),
    (u.filter mark).map label = stars.map Prod.snd ∧
    Stars Prod.fst Prod.snd stars ∧ Noncrossing Prod.fst stars
  window : ∀ u ∈ M.bounded, u.filter mark = [] → 4 ≤ u.length →
    Ordinary.Window (u.map label)

end Negami
