import CatalogCheck
import OrdinaryMasks

/-!
The empty-face and one-apex modes use the same signed unmasked graph.
An entry also supplies the full local corner word and the endpoint port
types. A link reads no letters and always applies the inverse change.
-/

namespace Negami.Words.Ordinary

open List Bridge

inductive Port
  | b | t | l | d | s
  deriving DecidableEq, Repr

structure Sector (L : Type) where
  tag : L
  word : Word
  first : Port
  last : Port

variable {V L : Type}

def Sector.spare (a : Sector L) : Bool := a.first == .b || a.first == .s
def Sector.rim (a : Sector L) : Bool := a.first == .d && a.last == .d

abbrev Data (L : Type) := Entry (Sector L)
abbrev Edge (V L : Type) := Search.Edge V (Data L)
abbrev Piece (V L : Type) := Arc V (Sector L)
abbrev Network (V L : Type) := Graph V (Sector L)
abbrev Prices (V L : Type) := Costs V (Sector L)

/-- The three additional checks used only by the ordinary modes. -/
def extraChecks (post : V → Bool) (G : Network V L) : Bool :=
  G.all fun a => decide (
    (a.label.z ≠ 0 → 3 < a.label.word.fixed.length) ∧
    (post a.src = true → a.label.tag.word = []) ∧
    (post a.src = false → a.label.word.fixed = [] →
      a.label.tag.rim = true → a.label.tag.word.length = 1))

def eligible (m : Mode) (l : Data L) : Bool :=
  match m with
  | .bare => l.word.fixed.isEmpty
  | .rim => l.word.fixed.isEmpty && l.tag.rim
  | .one h => decide (l.word.fixed.length ≤ h)

def starting (m : Mode) (l : Data L) : Bool :=
  match m with
  | .bare => l.tag.spare
  | .rim => true
  | .one h => l.word.fixed.length == h

def root (m : Mode) (post : V → Bool) (a : Edge V L) : Bool :=
  !post a.src && eligible m a.label && starting m a.label

def roots (m : Mode) (post : V → Bool) (G : Network V L) : Search.Roots (V × Mask) :=
  (G.filter (root m post)).map fun a => ((a.src, 0), (a.src, full))

def letters (m : Mode) (l : Data L) : Word :=
  match m with
  | .bare | .rim => l.tag.word
  | .one _ => l.word.fixed

def common (m : Mode) (e : Piece V L) : Word :=
  (letters m (entry e)).map e.src.frame.f

def step (m : Mode) (post : V → Bool) (a : Edge V L) (U : Mask) : Option Mask :=
  if post a.src then some U
  else if eligible m a.label then update m U (letters m a.label) else none

def edge (m : Mode) (post : V → Bool) (a : Edge V L) (U : Mask) :
    Option (Edge (V × Mask) L) :=
  (step m post a U).map fun M => refined a U (a.label.change.inv.mask M)

def graph (m : Mode) (post : V → Bool) (G : Network V L) : Network (V × Mask) L :=
  G.flatMap fun a => allMasks.filterMap (edge m post a)

variable {s t : Site V} {e : Piece V L} {es : List (Piece V L)}
    {m : Mode} {post : V → Bool} {G : Network V L} {d : Prices V L}
    {u : Word} {k : Search.Scale} {p : V → Int}

/-- The data supplied at one occurrence by the hypotheses of a mode. -/
structure Allowed (m : Mode) (post : V → Bool) (G : Network V L) (d : Prices V L)
    (e : Piece V L) : Prop where
  known : d.raw e ∈ G
  link : post e.src.vertex = true → letters m (entry e) = []
  angle : post e.src.vertex = false → eligible m (entry e) = true
  size : post e.src.vertex = false → m = .rim → (letters m (entry e)).length = 1

theorem inverse_letters (p : Frame) (w : Word) : (w.map p.f).map p.inv.f = w := by
  have h : p.inv.f ∘ p.f = id := funext p.left
  rw [map_map, h, map_id]

theorem local_state (e : Piece V L) (m : Mode) (u : Word) :
    (u ++ common m e).map e.src.frame.inv.f =
      u.map e.src.frame.inv.f ++ letters m (entry e) := by
  rw [common, map_append, inverse_letters]

theorem Allowed.local_step (h : Allowed m post G d e) (valid : Valid m (u ++ common m e)) :
    step m post (d.raw e) (e.src.frame.inv.mask (state m u)) =
      some (e.src.frame.inv.mask (state m (u ++ common m e))) := by
  change (if post e.src.vertex then some _
    else if eligible m (entry e) then update m _ (letters m (entry e)) else none) = _
  cases hp : post e.src.vertex with
  | true => simp [common, h.link hp]
  | false =>
    have ok := valid.inFrame e.src.frame.inv
    rw [local_state] at ok
    rw [ite_eq_right (by decide), ite_eq_left (h.angle hp), state_inFrame,
      state_inFrame, local_state]
    exact update_state ok (h.size hp)

theorem Allowed.member (h : Allowed m post G d e) (valid : Valid m (u ++ common m e)) :
    refined (d.raw e) (e.src.frame.inv.mask (state m u))
      (e.dst.frame.inv.mask (state m (u ++ common m e))) ∈ graph m post G := by
  refine mem_flatMap.mpr ⟨d.raw e, h.known,
    mem_filterMap.mpr ⟨_, mem_allMasks (e.src.frame.inv.mask (state m u)), ?_⟩⟩
  rw [edge, h.local_step valid, Option.map_some]
  change some (refined _ _ (e.change.inv.mask (e.src.frame.inv.mask _))) = _
  rw [← Frame.mask_mul, Arc.change, Frame.mul_inverse, Frame.inv_inv,
    Frame.mul_assoc, Frame.mul_inv, Frame.mul_one]

/-- Read the original arc list in place, transporting its prefix mask.
All endpoint labels and signed prices are retained. -/
theorem walk (route : Route s es t) (allowed : ∀ e ∈ es, Allowed m post G d e)
    (ok : Valid m (u ++ es.flatMap (common m))) :
    ∃ as, Search.Walk (graph m post G)
      (s.vertex, s.frame.inv.mask (state m u))
      (t.vertex, t.frame.inv.mask (state m (u ++ es.flatMap (common m)))) as ∧
      Search.cost as = Search.cost (es.map d.raw) ∧ Search.labels as = es.map entry := by
  induction route generalizing u with
  | nil =>
    rw [flatMap_nil, append_nil]
    exact ⟨[], .nil _, rfl, rfl⟩
  | @cons e es t tail ih =>
    rw [flatMap_cons, ← append_assoc] at ok ⊢
    have move := (allowed e mem_cons_self).member ok.prefix
    obtain ⟨as, path, cost, labels⟩ := ih
      (fun a ha => allowed a (mem_cons_of_mem e ha)) ok
    refine ⟨_, .cons move path, ?_, ?_⟩
    · rw [Search.cost, map_cons, Search.cost, cost]
      rfl
    · unfold Search.labels at *
      rw [map_cons, map_cons, labels]
      rfl

theorem graph_prices (ok : Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true)
    (m : Mode) : Search.Prices k (fun x => post x.1)
      ((graph m post G).map (Search.Edge.reduce (fun x => p x.1))) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  obtain ⟨a, origin, h⟩ := mem_flatMap.mp hb
  obtain ⟨U, _, he⟩ := mem_filterMap.mp h
  rw [edge] at he
  obtain ⟨M, _, rfl⟩ := Option.map_eq_some_iff.mp he
  exact (Search.priceCheck_iff.mp ok) (a.reduce p) (mem_map.mpr ⟨a, origin, rfl⟩)

end Negami.Words.Ordinary
