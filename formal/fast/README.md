# Native Lean check of the face inequalities

[FastConcrete.lean](FastConcrete.lean) exports
`Negami.Weights.Fast.concrete : Negami.Concrete.B.faceCheck Negami.Concrete.T = true`.
This supplies the face input to [the colored weight theorem](../weights/WeightFaces.lean).
The check uses the six-mode formulation at zero potential. Each mask graph starts
from the color choices, weights, rooted disk records and link records in the
[concrete Lean data](../data/ConcreteTable.lean).

## Replay

Use [the project replay](../README.md) from the formal directory. The seven uses of `native_decide` in this directory cover the common checks on frame indices, entries and prices, then the six search modes. [AuditFull](../graph/AuditFull.lean) checks the evaluation types along with the other numerical results. All modes read the same catalog and the same integer table as the rest of the proof.

## How the checked search works

* [FastRules](FastRules.lean) and [FastBuild](FastBuild.lean) reuse the ordinary
  mask updates and two-interval choices. They share rules across all pairs at
  a corner variant and across crossings with the same change of frame.
  Every required arc retains its own price.
* [FastAction](FastAction.lean) tracks the frame and, in the two-interval
  mode, six exact counts and the pairs missed by some available extra period.
  [FastPath](FastPath.lean) maps each witness in the original graph to a
  path with those same data.
* [FastGuess](FastGuess.lean) proposes distances using a queue. [FastRaw](FastRaw.lean)
  verifies the required inequalities on every mask transition. [FastHalves](FastHalves.lean)
  justifies the half charges from the complementary segment, and
  [FastScreen](FastScreen.lean) proves that the retained arcs include every
  step of a possible violation.
* [FastCore](FastCore.lean) and [FastDivide](FastDivide.lean) repeat the
  distance checks after bisecting the remaining endpoint pairs.
  [FastLeaf](FastLeaf.lean) proves soundness of the final depth-first search.
  A cache entry is written only after all affordable continuations have
  been checked. Reuse requires the same vertex and complete state at a
  previous price no greater than the current one. Exhaustion of a search
  recursion limit causes failure.
* [FastAudit](FastAudit.lean) and [FastData](FastData.lean) turn success into
  the original Boolean checks of [AllFaces](../words/AllFaces.lean).
