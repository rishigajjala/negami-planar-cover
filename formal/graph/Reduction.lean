import NoModel
import GraphCover
import PeripheralModel

/-!
# From a single fixed test to the graph theorem

This proof contains no native evaluations. The conclusion quantifies
over ordinary simple graphs, projections and arbitrary rotations.
No part of the drawing or its fold is an input to the Boolean test.
-/
namespace Negami
open Concrete

/-- In every rotation of every finite cover of K₁,₂,₂,₂ the total Euler
characteristic is nonpositive. -/
theorem euler_bound_of_checks (ok : allChecks = true)
    {V : Type} {G : Graph V} {π : V → KVertex} (h : G.IsCover K1222 π)
    (R : G.Rotation) : R.vertexCount + R.faceCount ≤ R.edgeCount := by
  apply Nat.le_of_not_lt
  intro pos
  obtain ⟨_,⟨H⟩⟩ := R.peripheral h pos
  obtain ⟨_,_,_,model⟩ := H.model
  exact no_model ok model

theorem no_cover_of_checks (ok : allChecks = true) : ¬K1222.HasPlanarCover := by
  rintro ⟨_,_,_,cover,plane⟩
  obtain ⟨R,pos⟩ := plane.positive cover
  exact Nat.not_lt_of_le (euler_bound_of_checks ok cover R) pos

#print axioms euler_bound_of_checks
#print axioms no_cover_of_checks

end Negami
