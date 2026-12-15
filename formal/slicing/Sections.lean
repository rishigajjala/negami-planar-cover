import Sweep

/-!
Heights at the finitely many vertex sections of a drawing.
Only darts going to the right will be used in the sweep. Their
heights are consulted only between their endpoints, inclusive.
-/

namespace Negami.Graph

variable {V : Type} (G : Graph V)

/-- An edge passing through a vertex section avoids every vertex
and every other through edge on that section. Two edges that are
both defined across an interval of sections cannot strictly reverse
order between its ends. -/
structure SectionDrawing (Y : Type) where
  xs : List V
  all : ∀ x, x ∈ xs
  xlt : V → V → Prop
  x_irrefl : ∀ a, ¬ xlt a a
  x_trans : ∀ a b c, xlt a b → xlt b c → xlt a c
  x_total : ∀ a b, a = b ∨ xlt a b ∨ xlt b a
  ylt : Y → Y → Prop
  y_irrefl : ∀ a, ¬ ylt a a
  y_trans : ∀ a b c, ylt a b → ylt b c → ylt a c
  y_total : ∀ a b, a = b ∨ ylt a b ∨ ylt b a
  y : V → Y
  h : G.Dart → V → Y
  start : ∀ d : G.Dart, h d d.val.1 = y d.val.1
  finish : ∀ d : G.Dart, h d d.val.2 = y d.val.2
  avoid : ∀ d : G.Dart, ∀ x, xlt d.val.1 x → xlt x d.val.2 → h d x ≠ y x
  separate : ∀ d e : G.Dart, ∀ x, xlt d.val.1 x → xlt x d.val.2 →
    xlt e.val.1 x → xlt x e.val.2 → h d x = h e x → d = e
  ordered : ∀ d e : G.Dart, ∀ x z, xlt x z →
    ¬ xlt x d.val.1 → ¬ xlt d.val.2 z → ¬ xlt x e.val.1 → ¬ xlt e.val.2 z →
    ylt (h d x) (h e x) → ¬ ylt (h e z) (h d z)

end Negami.Graph
