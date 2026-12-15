import FastLocal
import FastRim
import FastBare
import FastOne
import FastTwo
import FastThree
import FastMany

/-! Reassemble the seven separately evaluated parts. -/

namespace Negami.Weights.Fast

open Concrete

theorem concrete_check : check T B = true :=
  collect local_data rim_data bare_data one_data two_data three_data many_data

theorem concrete : B.faceCheck T = true := check_sound concrete_check

#print axioms check_sound
#print axioms concrete

end Negami.Weights.Fast
