import Std

/-! This input supplies natural numbers, not proof terms.  All constraints
on the resulting table are checked by Lean. -/
namespace Negami.Concrete

def certificate : String := include_str "../.build/certificate.hex"

end Negami.Concrete
