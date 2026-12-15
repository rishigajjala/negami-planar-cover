import FastAudit
import ConcreteCat

/-! Concrete frame numbers. The index law is checked on the exhaustive
frame list from the geometry modules. -/

namespace Negami.Weights.Fast

open Words

def codes : Codes := ⟨Concrete.frameArray, Concrete.frameNo⟩

def indexCheck : Bool :=
  decide (codes.code Frame.one = 0 ∧
    ∀ p ∈ Physical.frames, codes.pool[codes.code p]? = some p)

theorem valid_codes (success : indexCheck = true) : codes.Valid := by
  obtain ⟨one, lookup⟩ := of_decide_eq_true success
  exact ⟨one, fun p => lookup p (Physical.frames_all p)⟩

/-- Storage for the 64 masks on two copies of 35,230 colors.
Soundness of the screen checks does not assume this dimension. -/
def slots : Nat := 35230 * 2 * 64

def check (T : Catalog) (B : Table) : Bool := indexCheck && audit codes slots T B

theorem check_sound {T : Catalog} {B : Table} (success : check T B = true) :
    B.faceCheck T = true := by
  obtain ⟨known, checked⟩ := (Bool.and_eq_true _ _).mp success
  exact audit_sound (valid_codes known) checked

theorem collect {T : Catalog} {B : Table}
    (entry : (indexCheck && localCheck T B) = true)
    (rim : mode codes slots T B (.plain .rim) = true)
    (bare : mode codes slots T B (.plain .bare) = true)
    (one : mode codes slots T B (.plain (.one 1)) = true)
    (two : mode codes slots T B (.plain (.one 2)) = true)
    (three : mode codes slots T B (.plain (.one 3)) = true)
    (many : mode codes slots T B .many = true) : check T B = true := by
  obtain ⟨index, entries⟩ := (Bool.and_eq_true _ _).mp entry
  simp only [check, audit, Ordinary.modes, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨index, ⟨entries, bare, rim, one, two, three, True.intro⟩, many⟩

end Negami.Weights.Fast
