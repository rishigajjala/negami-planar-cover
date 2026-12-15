import FastData
import ConcreteTable

namespace Negami.Weights.Fast

open Concrete

theorem bare_data : mode codes slots T B (.plain .bare) = true := by native_decide

#print axioms bare_data

end Negami.Weights.Fast
