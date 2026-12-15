import ContinuousPlane
import Reduction

/-!
The same fixed certificate suffices for the formulation with Mathlib
simple graphs, neighborhood bijections and continuous curves in ℝ².
-/
namespace Negami.Plane

theorem no_drawing_of_checks (ok : Concrete.allChecks = true)
    {V : Type} [Finite V] (G : SimpleGraph V) (π : V → Option (Fin 6))
    (onto : Function.Surjective π)
    (hoods : ∀ v, Set.BijOn π (G.neighborSet v) (K.neighborSet (π v))) :
    ¬DrawsInPlane G := by
  intro drawn
  have h := cover onto hoods
  obtain ⟨e⟩ := h.has_edge
  obtain ⟨R,pos⟩ := drawn.positive e
  exact Nat.not_lt_of_le (euler_bound_of_checks ok h R) pos

#print axioms no_drawing_of_checks

end Negami.Plane
