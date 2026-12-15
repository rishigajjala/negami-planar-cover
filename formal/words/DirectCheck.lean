import SearchBridge
import SearchDirect

/-!
A closed validation function with no solver or distance inputs. The
direct search uses a queue for the segment bounds and full passes
after each bisection. Here true means both checks succeeded.
-/

namespace Negami.Words.Bridge

variable {V L α β : Type} [DecidableEq V] [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}
    {s : Site V} {es : List (Arc V L)}
    {post : V → Bool} {G : Graph V L} {d : Costs V L}
    {k : Search.Scale} {p : V → Int}

def scan (k : Search.Scale) (post : V → Bool) (G : Graph V L) (p : V → Int) : Bool :=
  let lift := Search.Edge.reduce (V := V × Mask) (L := Entry L) (fun x => p x.1)
  Search.Direct.many k frames accept ((expand post G 0).map lift) ((expand post G 1).map lift)

/-- Input consists only of constants, the bipartition, the unmasked
graph, and a proposed potential. The answer is true for a valid price
check and the absence of an accepted cheap two-segment walk. -/
def direct (k : Search.Scale) (post : V → Bool) (G : Graph V L) (p : V → Int) : Bool :=
  Search.priceCheck k post (G.map (Search.Edge.reduce p)) && !scan k post G p

private theorem guard_iff {x y : Bool} {P : Prop}
    (h : x = true → (y = true ↔ P)) :
    (x && !y) = true ↔ x = true ∧ ¬P := by
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  exact ⟨fun ⟨ok, safe⟩ => ⟨ok, mt (h ok).mpr safe⟩,
    fun ⟨ok, safe⟩ => ⟨ok, mt (h ok).mp safe⟩⟩

theorem scan_iff (ok : Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true) :
    scan k post G p = true ↔
    Search.ManyWitness k frames accept (expand post G 0) (expand post G 1) :=
  Search.Direct.many_raw_iff (V := V × Mask) (L := Entry L) (P := Frame)
    (k := k) (post := fun x => post x.1) (F := frames) (pass := accept)
    (G := expand post G 0) (C := expand post G 1) (fun x => p x.1)
    (expand_prices ok 0) (expand_prices ok 1)

theorem direct_iff : direct k post G p = true ↔
    Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true ∧
    ¬ Search.ManyWitness k frames accept (expand post G 0) (expand post G 1) := by
  exact guard_iff (x := Search.priceCheck k post (G.map (Search.Edge.reduce p)))
    (y := scan k post G p)
    (P := Search.ManyWitness k frames accept (expand post G 0) (expand post G 1))
    (scan_iff (k := k) (p := p) (post := post) (G := G))

/-- The answer is independent of the proposed distance lower bounds.
The checks on them are inside the search. This includes the zero bounds
used by the small executable regression test. -/
theorem validate_eq_direct (solve : Distances V L) (dist : Search.Halves (V × Mask)) :
    validate k post G p solve dist = direct k post G p := by
  have checked : validate k post G p solve dist = true ↔
      Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true ∧
      ¬ Search.ManyWitness k frames accept (expand post G 0) (expand post G 1) := by
    exact guard_iff (x := Search.priceCheck k post (G.map (Search.Edge.reduce p)))
      (y := detect k post G p solve dist)
      (P := Search.ManyWitness k frames accept (expand post G 0) (expand post G 1))
      (fun ok => Search.many_raw_iff (V := V × Mask) (L := Entry L) (P := Frame)
        (k := k) (post := fun x => post x.1) (F := frames) (pass := accept)
        (G := expand post G 0) (C := expand post G 1) solve dist (fun x => p x.1)
        (expand_prices ok 0) (expand_prices ok 1))
  exact Bool.eq_iff_iff.mpr (checked.trans direct_iff.symm)

/-- End-to-end implication for the multi-apex face comparison on a
given unmasked graph. The price bound refers to the original signed
occurrence list with no rotation, potential, or expansion. -/
theorem direct_bound (face : Face es s marks group label) (r : Recorded d post G es)
    (valid : direct k post G p = true) :
    k.cap ≤ Search.cost (es.map d.raw) := by
  have safe := (direct_iff.mp valid).2
  by_cases low : Search.cost (es.map d.raw) < k.cap
  · exact False.elim (safe (witness face r low))
  · omega

end Negami.Words.Bridge
