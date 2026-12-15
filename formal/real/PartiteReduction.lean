import Multipartite
import Realization
import PlaneReduction

/-!
Covers in the language of Mathlib and the geometric realization
of a finite simple graph. The single numerical hypothesis does not
depend on the graph or the number of sheets.
-/

namespace Negami.Plane
open SimpleGraph

variable {V : Type} [Finite V]

theorem no_curve_cover_of_checks (ok : Concrete.allChecks = true)
    (G : SimpleGraph V) (π : V → Vertex) (onto : Function.Surjective π)
    (hoods : ∀ v, Set.BijOn π (G.neighborSet v)
      ((completeMultipartiteGraph Parts).neighborSet (π v))) :
    ¬ DrawsInPlane G :=
  no_drawing_of_checks ok G (encode ∘ π) (encode_bijective.2.comp onto)
    (encode_neighborhoods G π hoods)

theorem no_embedding_of_checks (ok : Concrete.allChecks = true)
    (G : SimpleGraph V) (π : V → Vertex) (onto : Function.Surjective π)
    (hoods : ∀ v, Set.BijOn π (G.neighborSet v)
      ((completeMultipartiteGraph Parts).neighborSet (π v))) :
    ¬ ∃ f : space G → ℝ × ℝ, Continuous f ∧ Function.Injective f := by
  rintro ⟨f,ct,inj⟩
  exact no_curve_cover_of_checks ok G π onto hoods (draws_of_injection f ct inj)

#print axioms no_curve_cover_of_checks
#print axioms no_embedding_of_checks

end Negami.Plane
