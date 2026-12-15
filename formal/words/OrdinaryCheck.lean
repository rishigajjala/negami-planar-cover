import OrdinaryGraph

/-!
Executing the five ordinary modes. The root pairs begin in mask zero
and end in the full mask at the same underlying vertex. All angles
and links retain their own signed prices in the conclusion.
-/

namespace Negami.Words.Ordinary

open List Bridge

variable {V L : Type} {s : Site V} {e : Piece V L} {es : List (Piece V L)}
    {m : Mode} {post : V → Bool} {G : Network V L} {d : Prices V L}
    {k : Search.Scale} {p : V → Int}

def modes : List Mode := [.bare, .rim, .one 1, .one 2, .one 3]

theorem one_mem {h : Nat} (lo : 1 ≤ h) (hi : h ≤ 3) : Mode.one h ∈ modes := by
  simp [modes]
  omega

theorem root_mem (h : Allowed m post G d e) (pre : post e.src.vertex = false)
    (start : starting m (entry e) = true) :
    ((e.src.vertex, 0), (e.src.vertex, full)) ∈ roots m post G := by
  refine mem_map.mpr ⟨d.raw e, mem_filter.mpr ⟨h.known, ?_⟩, rfl⟩
  change (!post e.src.vertex && eligible m (entry e) && starting m (entry e)) = true
  simp [pre, h.angle pre, start]

theorem root_shape {r : (V × Mask) × (V × Mask)} (h : r ∈ roots m post G) :
    r.1.1 = r.2.1 ∧ r.1.2 = 0 ∧ r.2.2 = full := by
  obtain ⟨_, _, rfl⟩ := mem_map.mp h
  exact ⟨rfl, rfl, rfl⟩

theorem root_distinct {r : (V × Mask) × (V × Mask)} (h : r ∈ roots m post G) :
    r.1 ≠ r.2 := by
  intro he
  have sides := congrArg Prod.snd he
  rw [(root_shape h).2.1, (root_shape h).2.2] at sides
  exact (by decide : (0 : Mask) ≠ full) sides

/-- A rooted input for one of the five modes. This is generated from
the raw geometric data in OrdinaryFaces.lean. -/
structure Setup (m : Mode) (post : V → Bool) (G : Network V L) (d : Prices V L)
    (es : List (Piece V L)) (s : Site V) : Prop where
  route : Route s es s
  allowed : ∀ e ∈ es, Allowed m post G d e
  start : ((s.vertex, 0), (s.vertex, full)) ∈ roots m post G
  valid : Valid m (es.flatMap (common m))
  goal : state m (es.flatMap (common m)) = full

theorem Setup.witness (setup : Setup m post G d es s)
    (low : Search.cost (es.map d.raw) < k.cap) :
    Search.OrdinaryWitness k frames (roots m post G) (graph m post G) := by
  obtain ⟨as, path, cost, labels⟩ := walk (u := []) setup.route setup.allowed setup.valid
  rw [state_empty, Frame.mask_zero, nil_append, setup.goal, Frame.mask_full] at path
  refine ⟨_, _, as, setup.start, path, cost ▸ low, ?_⟩
  rw [labels, finish_entries]
  exact setup.route.identity

variable [DecidableEq V]

def search (k : Search.Scale) (post : V → Bool) (G : Network V L) (p : V → Int)
    (m : Mode) : Bool :=
  Search.Direct.ordinary k frames (roots m post G)
    ((graph m post G).map (Search.Edge.reduce (fun x => p x.1)))

theorem search_iff (ok : Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true) :
    search k post G p m = true ↔
    Search.OrdinaryWitness k frames (roots m post G) (graph m post G) :=
  Search.Direct.ordinary_raw_iff (V := V × Mask) (L := Data L) (P := Frame)
    (k := k) (post := fun x => post x.1) (F := frames)
    (G := graph m post G) (R := roots m post G)
    (fun x => p x.1) (graph_prices ok m) (fun _ h => root_distinct h)
    (fun _ h => congrArg p (root_shape h).1)

def tests (k : Search.Scale) (post : V → Bool) (G : Network V L) (p : V → Int) : Bool :=
  modes.all fun m => !search k post G p m

structure Verified (k : Search.Scale) (post : V → Bool) (G : Network V L) (p : V → Int) :
    Prop where
  tableOK : table post G = true
  extraOK : extraChecks post G = true
  priced : Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true
  passes : tests k post G p = true

theorem Setup.bound (setup : Setup m post G d es s) (hm : m ∈ modes)
    (ok : Verified k post G p) : k.cap ≤ Search.cost (es.map d.raw) := by
  by_cases low : Search.cost (es.map d.raw) < k.cap
  · have hit := (search_iff ok.priced).mpr (setup.witness low)
    have clear := all_eq_true.mp ok.passes m hm
    change (!search k post G p m) = true at clear
    rw [hit] at clear
    contradiction
  · omega

end Negami.Words.Ordinary
