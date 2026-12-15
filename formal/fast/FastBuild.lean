import FastRules

/-!
# Building the search input from the color rules

Rules are shared by the arcs of one corner variant. A link emits no
letters, so its rule depends only on its frame change. This leaves the
price indexed by the full directed link record and both actual colors.
-/

namespace Negami.Weights.Fast

open Words

def cornerData (T : Catalog) (i z : Nat) : Payload :=
  ⟨T.sector i z, T.exit i z, T.marks i z, z⟩

def crossingData (g : Frame) : Payload :=
  ⟨⟨.side ⟨0, 0, g⟩, [], .t, .t⟩, g, [], 0⟩

def crossRules (I : Codes) (test : Test) : Array Rule :=
  I.pool.map fun g => rule I test true (crossingData g)

def angleInput (I : Codes) (test : Test) (T : Catalog) (B : Table) : Input :=
  T.roots.toArray.flatMap fun i =>
    (T.entries i).toArray.flatMap fun z =>
      let code := rule I test false (cornerData T i z)
      (B.row T i).toArray.map fun xy =>
        ⟨vertex (xy.1, false), vertex (xy.2, true), B.alpha xy.1 xy.2 z, code⟩

def sideInput (I : Codes) (test : Test) (T : Catalog) (B : Table) : Input :=
  let codes := crossRules I test
  T.links.toArray.flatMap fun L =>
    let code := codes[I.code L.change]?.getD default
    let ends := (B.endsAt L.rev).toArray
    (B.endsAt L).toArray.flatMap fun y =>
      ends.map fun w =>
        ⟨vertex (y, true), vertex (w, false), B.fee L y w, code⟩

def build (I : Codes) (test : Test) (T : Catalog) (B : Table) : Input :=
  angleInput I test T B ++ sideInput I test T B

variable {I : Codes} {e : Edge} {T : Catalog} {B : Table}

theorem angle_source (h : e ∈ B.angles T) :
    ∃ i ∈ T.roots, ∃ xy ∈ B.row T i, ∃ z ∈ T.entries i,
      B.angleEdge T i xy.1 xy.2 z = e := by
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp h
  obtain ⟨xy, pair, he⟩ := List.mem_flatMap.mp he
  obtain ⟨z, hz, eq⟩ := List.mem_map.mp he
  exact ⟨i, hi, xy, pair, z, hz, eq⟩

theorem side_source (h : e ∈ B.links T) :
    ∃ L ∈ T.links, ∃ y ∈ B.endsAt L, ∃ w ∈ B.endsAt L.rev, B.sideEdge T L y w = e := by
  obtain ⟨L, hl, he⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, he⟩ := List.mem_flatMap.mp he
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp he
  exact ⟨L, hl, y, hy, w, hw, eq⟩

theorem describes_link (ok : I.Valid) (test : Test) (T : Catalog) (B : Table)
    (L : Link) (y w : Nat) :
    (crossRules I test)[I.code L.change]?.getD default =
      rule I test true (B.sideEdge T L y w).label := by
  rw [crossRules, Array.getElem?_map, ok.known]
  cases test <;> rfl

theorem loaded (ok : I.Valid) (test : Test) (T : Catalog) (B : Table) :
    Loaded I test (B.graph T) (build I test T B) := by
  intro e he
  rcases List.mem_append.mp he with left | right
  · obtain ⟨i, hi, xy, pair, z, hz, rfl⟩ := angle_source left
    refine ⟨_, Array.mem_append_left _ (Array.mem_flatMap.mpr
      ⟨i, List.mem_toArray.mpr hi, Array.mem_flatMap.mpr
        ⟨z, List.mem_toArray.mpr hz, Array.mem_map.mpr
          ⟨xy, List.mem_toArray.mpr pair, rfl⟩⟩⟩), ?_⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨L, hl, y, hy, w, hw, rfl⟩ := side_source right
    refine ⟨_, Array.mem_append_right _ (Array.mem_flatMap.mpr
      ⟨L, List.mem_toArray.mpr hl, Array.mem_flatMap.mpr
        ⟨y, List.mem_toArray.mpr hy, Array.mem_map.mpr
          ⟨w, List.mem_toArray.mpr hw, rfl⟩⟩⟩), ?_⟩
    exact ⟨rfl, rfl, rfl, describes_link ok test T B L y w⟩

/-- A successful mode excludes a violation in the uncompressed mask graph. -/
def mode (I : Codes) (slots : Nat) (T : Catalog) (B : Table) (test : Test) : Bool :=
  validate test.double slots (build I test T B)

theorem plain_mode (ok : I.Valid) {slots : Nat} {m : Ordinary.Mode}
    (passed : mode I slots T B (.plain m) = true) :
    ¬ Search.OrdinaryWitness Search.paper Bridge.frames
      (Ordinary.roots m Prod.snd (B.graph T)) (Ordinary.graph m Prod.snd (B.graph T)) :=
  (loaded ok (.plain m) T B).noOrdinary ok (size := slots) passed

theorem many_mode (ok : I.Valid) {slots : Nat}
    (passed : mode I slots T B .many = true) :
    ¬ Search.ManyWitness Search.paper Bridge.frames Bridge.accept
      (Bridge.expand Prod.snd (B.graph T) 0) (Bridge.expand Prod.snd (B.graph T) 1) :=
  (loaded ok .many T B).noMany ok (size := slots) passed

end Negami.Weights.Fast
