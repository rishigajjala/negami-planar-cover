import Graph

/-!
A sweep of a finite graph records a sequence of local changes to a list
of active edges, in bottom-to-top order. Each active edge is represented
by the dart pointing from the past into the future. At each vertex a
single interval of the list ends and is replaced by a single interval
of newly active edges. Either interval is allowed to be empty.
-/

namespace Negami.Graph

variable {V : Type} (G : Graph V)

inductive Sweep : List G.Dart → List V → List G.Dart → Prop where
  | nil (xs : List G.Dart) : Sweep xs [] xs
  | step {x : V} {left ins outs right tail : List G.Dart} {vs : List V}
      (here : ∀ d : G.Dart, d.val.1 = x ↔ d ∈ ins.map G.flip ++ outs)
      (nd : (ins.map G.flip ++ outs).Nodup)
      (rest : Sweep (left ++ outs ++ right) vs tail) :
      Sweep (left ++ ins ++ right) (x :: vs) tail

def SweepPlanar : Prop :=
  ∃ vs : List V, vs.Nodup ∧ (∀ x, x ∈ vs) ∧ G.Sweep [] vs []

end Negami.Graph
