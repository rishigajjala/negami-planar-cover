import LocalChecks

/-!
The full numerical assertions on the layout and the links.
The explicitly named theorems below use Lean's native evaluation.
-/
namespace Negami.Concrete

theorem compatibleVerified : compatibleCheck = true := by native_decide
theorem reverseVerified : reverseCheck = true := by native_decide
theorem blocksVerified : blockCheck = true := by native_decide
theorem rootsVerified : rootCheck = true := by native_decide
theorem assignmentsVerified : assignmentCheck = true := by native_decide
theorem paymentsVerified : paymentCheck = true := by native_decide

theorem layout : B.Layout T :=
  layout_of reverseVerified blocksVerified rootsVerified assignmentsVerified

theorem paid : B.Paid T := paid_of paymentsVerified

#print axioms layout
#print axioms paid

end Negami.Concrete
