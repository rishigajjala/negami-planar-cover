import FastPath

/-!
# Numeric mask rules

The choices, eligibility and mask updates are the original functions
proved correct in the word modules. The two additional lookup tables
are used only by the heuristic queue. All pruning checks use the
explicit transitions.
-/

namespace Negami.Weights.Fast

open Words

inductive Test
  | plain (m : Ordinary.Mode)
  | many

def Test.double : Test → Bool
  | .plain _ => false
  | .many => true

def sample (post : Bool) (a : Payload) : Edge :=
  ⟨(0, post), (0, !post), a, 0, 0⟩

def transport (a : Payload) (u v : Mask) : Nat × Nat :=
  (u.toNat, (a.change.inv.mask v).toNat)

def normal (m : Ordinary.Mode) (post : Bool) (a : Payload) : Moves :=
  (allMasks.filterMap fun u =>
    (Ordinary.step m Prod.snd (sample post a) u).map (transport a u)).toArray

def multi (post : Bool) (a : Payload) (n : Nat) : Moves :=
  ((Bridge.options Prod.snd (sample post a) n).map fun p => transport a p.1 p.2).toArray

def lookup (rev : Bool) (moves : Moves) : Lookup :=
  moves.foldl (fun out m =>
    let x := if rev then m.2 else m.1
    let y := if rev then m.1 else m.2
    out.setIfInBounds x (y :: out[x]?.getD [])) (Array.replicate 64 [])

def rule (I : Codes) (test : Test) (post : Bool) (a : Payload) : Rule :=
  let start := match test with
    | .plain m => Ordinary.root m Prod.snd (sample post a)
    | .many => false
  let norm := match test with
    | .plain m => normal m post a
    | .many => multi post a 0
  let close := match test with
    | .plain _ => #[]
    | .many => multi post a 1
  ⟨start, I.action test.double a.change a.word, norm, close,
    lookup false norm, lookup true norm⟩

structure Describes (I : Codes) (test : Test) (e : Edge) (r : Raw) : Prop where
  src : r.x = vertex e.src
  dst : r.y = vertex e.dst
  price : (r.w : Int) = e.price
  same : r.rule = rule I test e.src.2 e.label

def Loaded (I : Codes) (test : Test) (G : Weights.Graph) (a : Input) : Prop :=
  ∀ e ∈ G, ∃ r ∈ a, Describes I test e r

variable {I : Codes} {G : Weights.Graph} {a : Input} {test : Test} {e : Edge} {r : Raw}
  {m : Ordinary.Mode}

theorem Describes.refine (h : Describes I test e r) (u v : Mask) :
    Represents I test.double (Bridge.refined e u (e.label.change.inv.mask v))
      (r.edge (transport e.label u v)) := by
  refine ⟨?_, ?_, h.price, ?_⟩
  · rw [Raw.edge, h.src]
    rfl
  · rw [Raw.edge, h.dst]
    rfl
  · rw [Raw.edge, h.same]
    rfl

theorem Loaded.starts (h : Loaded I (.plain m) G a) :
    Rooted (Ordinary.roots m Prod.snd G) a.roots := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  obtain ⟨mem, start⟩ := List.mem_filter.mp he
  obtain ⟨r, hr, eq⟩ := h e mem
  refine Input.roots_iff.mpr ⟨r, hr, ?_, ?_⟩
  · rw [eq.same]
    exact start
  · rw [Raw.pair, eq.src]
    rfl

theorem Loaded.ordinary (h : Loaded I (.plain m) G a) :
    Packed I false (Ordinary.graph m Prod.snd G) a.graph := by
  intro b hb
  obtain ⟨e, he, he'⟩ := List.mem_flatMap.mp hb
  obtain ⟨u, hu, edge⟩ := List.mem_filterMap.mp he'
  rw [Ordinary.edge] at edge
  obtain ⟨v, step, rfl⟩ := Option.map_eq_some_iff.mp edge
  obtain ⟨r, hr, desc⟩ := h e he
  refine ⟨_, Input.graph_iff.mpr ⟨r, hr, transport e.label u v, ?_, rfl⟩, desc.refine u v⟩
  rw [desc.same]
  change transport e.label u v ∈ normal m e.src.2 e.label
  have eq : Ordinary.step m Prod.snd (sample e.src.2 e.label) u = some v := step
  exact List.mem_toArray.mpr (List.mem_filterMap.mpr ⟨u, hu, by rw [eq]; rfl⟩)

theorem Loaded.double (h : Loaded I .many G a) (closing : Bool) :
    Packed I true (Bridge.expand Prod.snd G closing.toNat)
      (if closing then a.closes else a.graph) := by
  intro b hb
  obtain ⟨e, he, he'⟩ := List.mem_flatMap.mp hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
  obtain ⟨r, hr, desc⟩ := h e he
  have inMoves : transport e.label p.1 p.2 ∈ multi e.src.2 e.label closing.toNat :=
    List.mem_toArray.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine ⟨_, ?_, desc.refine p.1 p.2⟩
  cases closing with
  | false =>
    refine Input.graph_iff.mpr ⟨r, hr, _, ?_, rfl⟩
    rw [desc.same]
    exact inMoves
  | true =>
    refine Input.closes_iff.mpr ⟨r, hr, _, ?_, rfl⟩
    rw [desc.same]
    exact inMoves

theorem Loaded.noOrdinary (ok : I.Valid) (h : Loaded I (.plain m) G a) {size : Nat}
    (passed : validate false size a = true) :
    ¬ Search.OrdinaryWitness Search.paper Bridge.frames (Ordinary.roots m Prod.snd G)
      (Ordinary.graph m Prod.snd G) :=
  no_ordinary ok h.ordinary h.starts (validate_ordinary passed)

theorem Loaded.noMany (ok : I.Valid) (h : Loaded I .many G a) {size : Nat}
    (passed : validate true size a = true) :
    ¬ Search.ManyWitness Search.paper Bridge.frames Bridge.accept
      (Bridge.expand Prod.snd G 0) (Bridge.expand Prod.snd G 1) :=
  no_many ok (h.double false) (h.double true) (validate_many passed)

end Negami.Weights.Fast
