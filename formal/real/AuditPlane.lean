import K1222
import AuditPlaneLogic
import AuditFull

namespace Negami.Audit
open Lean Elab Command

run_cmd do
  let expected := (← collectAxioms ``Negami.no_planar_cover).filter (!standard ·)
  for name in #[``Plane.no_planar_cover, ``Plane.no_curve_cover, ``Plane.no_embedding] do
    let actual := (← collectAxioms name).filter (!standard ·)
    unless actual.size == expected.size && expected.all actual.contains do
      throwError "Unexpected numerical dependencies at {name}."
    logInfo m!"{name} uses exactly the same {actual.size} numerical evaluations."

end Negami.Audit
