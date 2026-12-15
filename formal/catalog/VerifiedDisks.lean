import DiskTests
namespace Negami.Physical

/-- Non-strip nodes with all label and mark choices, including single triangles. -/
theorem localVerified : localComplete = true := by native_decide

/-- Two through nineteen triangles, both directions, all site labels and flags.
For fourteen through nineteen, a further period is also compared. -/
theorem stripVerified : stripComplete = true := by native_decide

#print axioms localVerified
#print axioms stripVerified
end Negami.Physical
