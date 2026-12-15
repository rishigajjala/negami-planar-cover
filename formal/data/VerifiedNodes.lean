import NodeBound
import ConcreteTable

namespace Negami.Concrete
open Weights

/-- Every rooted type has a selected representative in its rotation. -/
theorem coverageVerified : Local.coverage T (Local.seeds B T) = true := by native_decide

/-- The maximum is checked for each initial color and common variant. -/
theorem nodesVerified : Local.verify B T (Local.seeds B T) = true := by native_decide

#print axioms coverageVerified
#print axioms nodesVerified

end Negami.Concrete
