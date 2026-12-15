import StarsRows
import StripRows

/-!
Contracting a peripheral component to its decorated map.
A retained row comes from a single site. Every other row contains
a one-angle occurrence. The neighboring angles then decide between
an isolated triangle, a strip in one of the two directions, and a
central triangle or quadrangle with all of its leaf triangles.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type}

theorem classify {H : Peripheral D} {q : List (Slot D)} (v : H.Row q) :
    Local H.tour H.unit q := by
  obtain ⟨a,h⟩ := exists_mem_of_ne_nil q v.closed.nonempty
  cases a with
  | v _ => exact kept_row v h
  | p _ =>
    obtain ⟨x,mem,t⟩ := v.has_tip h
    rcases H.status t.near with one | two | three
    · exact isolated v mem t one.clear
    · exact stripF_row v mem t two
    rcases H.status (H.exposed_data t.first).1 with one | two | many
    · exact isolated v mem t (t.around.trans one.clear)
    · exact stripB_row v mem t two
    · exact center_row v mem t three many

/-- Produce a finite system of paired ports, with valid physical
labels, bounded facial words and strictly positive Euler surplus. -/
theorem model (H : Peripheral D) :
    ∃ (P : Type) (M : Incidence P) (item : P → Item), Model M item :=
  H.from_rows (fun _ sub nd cy => classify ⟨sub,nd,cy⟩)

end Negami.Peripheral
