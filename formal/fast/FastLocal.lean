import FastData
import ConcreteTable

namespace Negami.Weights.Fast

open Concrete

theorem local_data : (indexCheck && localCheck T B) = true := by native_decide

#print axioms local_data

end Negami.Weights.Fast
