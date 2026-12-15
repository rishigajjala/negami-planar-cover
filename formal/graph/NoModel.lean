import Realize
import WeightFaces
import NodeBound
import FastData

/-!
The logical reduction to one closed Boolean statement. This module
does not import the instances of native evaluation.
-/
namespace Negami.Concrete

open Physical Weights

def allChecks : Bool :=
  localComplete && stripComplete && compatibleCheck && reverseCheck &&
  blockCheck && rootCheck && assignmentCheck && paymentCheck &&
  Local.coverage T (Local.seeds B T) && Local.verify B T (Local.seeds B T) &&
  Fast.check T B

theorem no_model (verified : allChecks = true)
    {P : Type} {M : Incidence P} {item : P → Item} (model : Model M item) : False := by
  simp only [allChecks, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨small,long⟩,compatible⟩,rev⟩,bl⟩,rt⟩,as⟩,pay⟩,co⟩,cost⟩,face⟩ := verified
  obtain ⟨r,geom⟩ := realize model small long compatible
  exact ruled_out r model.euler geom (layout_of rev bl rt as) (paid_of pay)
    (Local.coverage_sound co) (Local.verify_sound cost) (Fast.check_sound face)

#print axioms no_model

end Negami.Concrete
