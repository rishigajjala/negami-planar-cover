import FastData
import ConcreteTable

namespace Negami.Weights.Fast

open Concrete

theorem many_data : mode codes slots T B (.many) = true := by native_decide

#print axioms many_data

end Negami.Weights.Fast
