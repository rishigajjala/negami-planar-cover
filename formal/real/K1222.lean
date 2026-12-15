import PartiteReduction
import NoDrawing

/-!
# The graph K₁,₂,₂,₂ has no finite planar cover

The family Parts has type Fin 1 at index 0 and type Fin 2 at
the remaining indices 1, 2 and 3. Both conclusions refer to the
same base graph, Mathlib's completeMultipartiteGraph Parts.
-/

namespace Negami.Plane
open SimpleGraph

variable {V : Type} [Finite V]

/-- Crossing-free continuous curves for the edges. -/
theorem no_curve_cover (G : SimpleGraph V) (π : V → Vertex) (onto : Function.Surjective π)
    (hoods : ∀ v, Set.BijOn π (G.neighborSet v)
      ((completeMultipartiteGraph Parts).neighborSet (π v))) :
    ¬ DrawsInPlane G :=
  no_curve_cover_of_checks verified G π onto hoods

/-- Continuous injections of the geometric realization into the plane. -/
theorem no_embedding (G : SimpleGraph V) (π : V → Vertex) (onto : Function.Surjective π)
    (hoods : ∀ v, Set.BijOn π (G.neighborSet v)
      ((completeMultipartiteGraph Parts).neighborSet (π v))) :
    ¬ ∃ f : space G → ℝ × ℝ, Continuous f ∧ Function.Injective f :=
  no_embedding_of_checks verified G π onto hoods

#print axioms no_embedding

end Negami.Plane
