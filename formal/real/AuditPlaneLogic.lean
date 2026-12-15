import PartiteReduction
import AuditLogic

namespace Negami.Audit
open Lean Elab Command

run_cmd do
  for n in #[``Plane.ArcDrawing.polygonal, ``Plane.DrawsInPlane.positive,
      ``Plane.no_drawing_of_checks, ``Plane.no_curve_cover_of_checks,
      ``Plane.no_embedding_of_checks] do
    let deps ← collectAxioms n
    unless deps.all standard do
      throwError "Unexpected dependency for {n}: {deps}"
    logInfo m!"{n} uses only the three standard logical axioms."

end Negami.Audit
