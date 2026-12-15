import Reduction
import VerifiedDisks
import VerifiedLocal
import VerifiedNodes
import FastConcrete

/-!
# The finite planar cover obstruction

The evaluations occur in the four imported verification branches.
See Reduction.lean for the corresponding implication with the numerical
assertion as an explicit hypothesis.
-/
namespace Negami
open Physical Concrete Weights

theorem verified : allChecks = true := by
  simp only [allChecks, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨localVerified,stripVerified⟩,compatibleVerified⟩,reverseVerified⟩,
    blocksVerified⟩,rootsVerified⟩,assignmentsVerified⟩,paymentsVerified⟩,coverageVerified⟩,
    nodesVerified⟩,Fast.concrete_check⟩

/-- No rotation of a finite cover has positive total Euler characteristic. -/
theorem cover_euler_bound {V : Type} {G : Negami.Graph V} {π : V → KVertex}
    (h : G.IsCover K1222 π) (R : G.Rotation) :
    R.vertexCount + R.faceCount ≤ R.edgeCount :=
  euler_bound_of_checks verified h R

/-- The complete multipartite graph with part sizes 1,2,2,2 has no
finite planar cover. -/
theorem no_planar_cover : ¬K1222.HasPlanarCover := no_cover_of_checks verified

#print axioms no_planar_cover

end Negami
