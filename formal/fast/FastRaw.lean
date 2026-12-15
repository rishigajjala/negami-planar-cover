import FastHalves

/-!
# Unexpanded priced arcs

One shared rule per kind of corner or crossing supplies all permitted
mask transitions. The flattened normal and closing graphs below are
mathematical specifications. The executable checker streams the
transitions of each arc, materializing only those that survive the
initial bounds.
-/

namespace Negami.Weights.Fast

abbrev Moves := Array (Nat × Nat)
abbrev Lookup := Array (List Nat)

structure Rule where
  start : Bool
  act : Action
  norm : Moves
  close : Moves
  forward : Lookup
  reverse : Lookup
  deriving Inhabited

structure Raw where
  x : Nat
  y : Nat
  w : Nat
  rule : Rule
  deriving Inhabited

abbrev Input := Array Raw

namespace Raw

@[inline] def edge (r : Raw) (move : Nat × Nat) : Arc :=
  ⟨64 * r.x + move.1, 64 * r.y + move.2, r.w, r.rule.act⟩

def pair (r : Raw) : Pair := (64*r.x, 64*r.x+63)

end Raw

namespace Input

def graph (a : Input) : Graph := a.flatMap fun r => r.rule.norm.map r.edge

def closes (a : Input) : Graph := a.flatMap fun r => r.rule.close.map r.edge

def roots (a : Input) : Pairs := (a.filter (·.rule.start)).map Raw.pair

variable {a : Input} {e : Arc} {p : Pair}

theorem graph_iff : e ∈ graph a ↔
    ∃ r ∈ a, ∃ m ∈ r.rule.norm, r.edge m = e := by
  simp [graph, Array.mem_flatMap, Array.mem_map]

theorem closes_iff : e ∈ closes a ↔
    ∃ r ∈ a, ∃ m ∈ r.rule.close, r.edge m = e := by
  simp [closes, Array.mem_flatMap, Array.mem_map]

theorem roots_iff : p ∈ roots a ↔
    ∃ r ∈ a, r.rule.start = true ∧ r.pair = p := by
  simp [roots, Array.mem_map, Array.mem_filter, and_assoc]

end Input

abbrev Starts := Array Bool

namespace Starts

@[inline] def marked (s : Starts) (x : Nat) : Bool := s[x]?.getD false

def pair (many : Bool) (x : Nat) : Pair := if many then (x*3, x*3+2) else (x, x+63)

def pairs (many : Bool) (s : Starts) : Pairs :=
  ((Array.range s.size).filter (marked s)).map (pair many)

theorem member {s : Starts} {i : Nat} (many : Bool) (h : marked s i = true) :
    pair many i ∈ pairs many s := by
  have lt : i < s.size := by
    by_cases hl : i < s.size
    · exact hl
    · simp [marked, hl] at h
  exact Array.mem_map.mpr ⟨i, Array.mem_filter.mpr ⟨Array.mem_range.mpr lt, h⟩, rfl⟩

end Starts

namespace Early

variable (h : Early) (s : Starts)

@[inline] def checkOrd (r : Raw) : Bool :=
  (!r.rule.start || (Starts.marked s (64*r.x) && h.final.startOK r.pair)) &&
  r.rule.norm.all fun m => h.final.arcOK (r.edge m)

@[inline] def checkMany (r : Raw) : Bool :=
  (r.rule.norm.all fun m => h.base.arcOK (r.edge m) && h.final.arcOK (r.edge m)) &&
  (r.rule.close.all fun m => Starts.marked s (r.edge m).v && h.closeOK (r.edge m))

def check (many : Bool) (a : Input) : Bool :=
  if many then a.all (h.checkMany s) else a.all (h.checkOrd s)

variable {h s} {a : Input}

theorem ordinary (ok : h.check s false a = true) :
    h.final.Valid a.graph a.roots ∧ ∀ p ∈ a.roots, p ∈ Starts.pairs false s := by
  simp only [check, Bool.false_eq_true, ↓reduceIte, Array.all_eq_true_iff_forall_mem,
    checkOrd, Bounds.arcOK, Bounds.startOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ok
  have ready : ∀ p ∈ a.roots, Starts.marked s p.1 = true ∧
      atD h.final.f p.1 = 0 ∧ atD h.final.b p.2 = 0 := by
    intro p hp
    obtain ⟨r, hr, root, rfl⟩ := Input.roots_iff.mp hp
    exact ((ok r hr).1.resolve_left (by simp [root]))
  have edges : ∀ e ∈ a.graph, atD h.final.f e.v ≤ atD h.final.f e.u + e.w ∧
      atD h.final.b e.u ≤ e.w + atD h.final.b e.v := by
    intro e he
    obtain ⟨r, hr, m, hm, rfl⟩ := Input.graph_iff.mp he
    exact (ok r hr).2 _ hm
  refine ⟨⟨fun _ hp => (ready _ hp).2, fun _ he => (edges _ he).1,
    fun _ he => (edges _ he).2⟩, ?_⟩
  intro p hp
  obtain ⟨r, _, _, rfl⟩ := Input.roots_iff.mp hp
  exact Starts.member false (ready _ hp).1

theorem double (ok : h.check s true a = true) :
    h.Valid a.graph a.closes ∧
      ∀ v, Boundary a.closes v → (v*3, v*3+2) ∈ Starts.pairs true s := by
  simp only [check, ↓reduceIte, Array.all_eq_true_iff_forall_mem, checkMany, Bounds.arcOK,
    Bool.and_eq_true, decide_eq_true_eq] at ok
  have edges : ∀ e ∈ a.graph,
      (atD h.base.f e.v ≤ atD h.base.f e.u + e.w ∧ atD h.base.b e.u ≤ e.w + atD h.base.b e.v) ∧
      (atD h.final.f e.v ≤ atD h.final.f e.u + e.w ∧ atD h.final.b e.u ≤ e.w + atD h.final.b e.v) := by
    intro e he
    obtain ⟨r, hr, m, hm, rfl⟩ := Input.graph_iff.mp he
    exact (ok r hr).1 _ hm
  have last : ∀ e ∈ a.closes, Starts.marked s e.v = true ∧ h.closeOK e = true := by
    intro e he
    obtain ⟨r, hr, m, hm, rfl⟩ := Input.closes_iff.mp he
    exact (ok r hr).2 _ hm
  refine ⟨⟨⟨by simp, fun _ he => (edges _ he).1.1, fun _ he => (edges _ he).1.2⟩,
    ⟨by simp, fun _ he => (edges _ he).2.1, fun _ he => (edges _ he).2.2⟩,
    fun _ he => (last _ he).2⟩, ?_⟩
  rintro v ⟨e, he, rfl⟩
  exact Starts.member true (last _ he).1

end Early

end Negami.Weights.Fast
