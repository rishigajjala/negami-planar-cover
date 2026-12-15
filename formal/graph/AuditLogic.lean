import Lean
import Reduction

/-! Inspect the two conditional theorems in an environment containing
no application of native evaluation. This audit is separate from the proof. -/
namespace Negami.Audit
open Lean Elab Command

def standard (n : Name) : Bool :=
  #[``propext, ``Classical.choice, ``Quot.sound].contains n

run_cmd do
  for n in #[``euler_bound_of_checks, ``no_cover_of_checks] do
    let deps ← collectAxioms n
    unless deps.all standard do
      throwError "Unexpected dependency for {n}: {deps}"
    logInfo m!"{n} uses only the three standard logical axioms."

end Negami.Audit
