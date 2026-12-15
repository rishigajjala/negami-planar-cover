import PlaneGraph
import Polygonal
import Straighten
import ArcRegions

/-!
The real-plane implication. All of this file is independent of
the covering argument, the certificate, and the weight inequalities.
-/
namespace Negami.Plane
variable {V : Type} {G : Graph V} {p : V → Point}

theorem ArcDrawing.polygonal [Finite V] (A : ArcDrawing G p) : Polygonal G := by
  obtain ⟨R,joined⟩ := A.regions
  exact R.straighten joined

theorem DrawsInPlane.positive [Finite V] {H : SimpleGraph V} (drawn : DrawsInPlane H)
    (e : (underlying H).Dart) :
    ∃ R : (underlying H).Rotation, R.edgeCount < R.vertexCount + R.faceCount := by
  obtain ⟨_,⟨A⟩⟩ := drawn.arcs
  exact A.polygonal.positive e

#print axioms ArcDrawing.polygonal
#print axioms DrawsInPlane.positive

end Negami.Plane
