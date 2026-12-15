import FastData
import ConcreteTable

namespace Negami.Weights.Fast

open Concrete

theorem three_data : mode codes slots T B (.plain (.one 3)) = true := by native_decide

#print axioms three_data

end Negami.Weights.Fast
