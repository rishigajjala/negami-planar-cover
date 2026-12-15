import FastData
import ConcreteTable

namespace Negami.Weights.Fast

open Concrete

theorem one_data : mode codes slots T B (.plain (.one 1)) = true := by native_decide

#print axioms one_data

end Negami.Weights.Fast
