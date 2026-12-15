import AuditLogic
import NoPlanarCover

/-!
This file is only an audit. It is not used to prove either theorem.
Check the proposition of every additional axiom in the final proof
against its corresponding numerical assertion.
-/
namespace Negami.Audit

open Lean Elab Command Physical Concrete Weights.Fast

run_cmd do
  let claims := #[
    ``localVerified, ``stripVerified,
    ``compatibleVerified, ``reverseVerified, ``blocksVerified, ``rootsVerified,
    ``assignmentsVerified, ``paymentsVerified, ``coverageVerified, ``nodesVerified,
    ``local_data, ``rim_data, ``bare_data, ``one_data, ``two_data, ``three_data, ``many_data]
  let mut seen : Array Name := #[]
  for claim in claims do
    let deps ← collectAxioms claim
    let #[key] := deps.filter (!standard ·)
      | throwError "Wrong number of evaluation dependencies for {claim}"
    if seen.contains key then throwError "Duplicate dependency {key}"
    seen := seen.push key
    let .axiomInfo ax ← getConstInfo key | throwError "Expected a native axiom at {key}"
    let prop := (← getConstInfo claim).type
    let expected ← liftTermElabM do
      let test ← Meta.mkDecide prop
      Meta.mkEq test (mkConst ``Bool.true)
    unless ax.type == expected do
      throwError "The evaluation axiom for {claim} has an unexpected type"
    logInfo m!"{key} checks {prop}"
  for goal in #[``verified, ``cover_euler_bound, ``no_planar_cover] do
    let deps ← collectAxioms goal
    let actual := deps.filter (!standard ·)
    unless actual.size == seen.size && seen.all actual.contains do
      throwError "Unexpected dependencies in {goal}: {actual}"
    logInfo m!"{goal} verified with exactly {seen.size} checked evaluation dependencies."

end Negami.Audit
