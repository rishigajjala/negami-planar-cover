import PlaneReduction
import NoPlanarCover

/-!
# No finite planar cover of the octahedron with a universal vertex

The vertex set of K is one additional point and the six labels.
Two vertices are adjacent if and only if they lie in different parts.
No hypothesis concerns rotations, Euler characteristic, or the geometry
of the fibers.
-/
namespace Negami.Plane

theorem no_planar_cover {V : Type} [Finite V] (G : SimpleGraph V)
    (π : V → Option (Fin 6)) (onto : Function.Surjective π)
    (hoods : ∀ v, Set.BijOn π (G.neighborSet v) (K.neighborSet (π v))) :
    ¬DrawsInPlane G :=
  no_drawing_of_checks verified G π onto hoods

#print axioms no_planar_cover

end Negami.Plane
