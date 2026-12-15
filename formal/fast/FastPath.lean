import FastAction
import FastGuess

/-!
# From the original witness types to numeric paths

Every edge of each mask graph will have a representative with the same
weight and the prescribed action. This suffices for coverage even if a
numeric representation ever identifies two graph objects.
-/

namespace Negami.Weights.Fast

open Words

abbrev Node := Vertex × Mask
abbrev Masked := Ordinary.Edge Node Tag
abbrev Network := Ordinary.Network Node Tag
abbrev Payload := Ordinary.Data Tag

def vertex (v : Vertex) := 2 * v.1 + v.2.toNat

def slot (v : Node) := 64 * vertex v.1 + v.2.toNat

def endAt (p : Frame) (es : Network) := Bridge.frames.finish p (Search.labels es)

def events (many : Bool) (p : Frame) (es : Network) : List Corner :=
  if many then (Bridge.frames.read p (Search.labels es)).map Bridge.emit else []

theorem end_append (p : Frame) (es fs : Network) :
    endAt p (es ++ fs) = endAt (endAt p es) fs := by
  rw [endAt, Search.labels_append, Search.Frames.finish_append]
  rfl

theorem events_append (many : Bool) (p : Frame) (es fs : Network) :
    events many p (es ++ fs) = events many p es ++ events many (endAt p es) fs := by
  cases many <;> simp [events, Search.Frames.read_append, endAt]

theorem events_cons (many : Bool) (p : Frame) (e : Masked) (es : Network) :
    events many p (e :: es) =
      (if many then [Corner.inFrame p e.label.word] else []) ++
        events many (p.mul e.label.change) es := by
  cases many <;> rfl

structure Represents (I : Codes) (many : Bool) (e : Masked) (a : Arc) : Prop where
  src : a.u = slot e.src
  dst : a.v = slot e.dst
  price : (a.w : Int) = e.price
  step : a.act = I.action many e.label.change e.label.word

def Packed (I : Codes) (many : Bool) (G : Network) (g : Graph) : Prop :=
  ∀ e ∈ G, ∃ a ∈ g, Represents I many e a

variable {I : Codes} {many : Bool} {G C es : Network} {g c : Graph} {s t : Node}
  {p : Frame} {q : State} {cs : List Corner}

theorem Packed.walk (ok : I.Valid) (pack : Packed I many G g)
    (path : Search.Walk G s t es) (start : q.Tracks (I.code p) cs) :
    ∃ r n, Run g (slot s) q (slot t) r n ∧ (n : Int) = Search.cost es ∧
      r.Tracks (I.code (endAt p es)) (cs ++ events many p es) := by
  induction path generalizing q p cs with
  | nil =>
    refine ⟨q, 0, .nil _ _, rfl, ?_⟩
    simpa [events, endAt, Search.labels, Search.Frames.finish, Search.Frames.read] using start
  | @cons e _ es he _ ih =>
    obtain ⟨a, ha, rep⟩ := pack e he
    have next := Codes.step ok start many e.label.change e.label.word
    rw [← rep.step] at next
    obtain ⟨r, n, run, cost, counts⟩ := ih next
    rw [← rep.dst] at run
    rw [← rep.src]
    refine ⟨r, a.w + n, .cons ha run, ?_, ?_⟩
    · rw [Int.natCast_add, cost, rep.price, Search.cost]
    · rw [events_cons, ← List.append_assoc]
      exact counts

theorem Packed.segment (ok : I.Valid) (pack : Packed I true G g) (closes : Packed I true C c)
    (path : Search.Segment G C s t es) (start : q.Tracks (I.code p) cs) :
    ∃ r n, Segment g c (slot s) q (slot t) r n ∧ (n : Int) = Search.cost es ∧
      r.Tracks (I.code (endAt p es)) (cs ++ events true p es) := by
  cases path with
  | @close pre e first last =>
    obtain ⟨r, n, run, cost, counts⟩ := pack.walk ok first start
    obtain ⟨a, ha, rep⟩ := closes _ last
    rw [← rep.src] at run
    rw [← rep.dst]
    refine ⟨r.step a.act, n + a.w, .close run ha, ?_, ?_⟩
    · rw [Int.natCast_add, cost, rep.price, Search.cost_append, Search.cost, Search.cost,
        Int.add_zero]
    · rw [events_append, ← List.append_assoc, end_append, rep.step]
      exact Codes.step ok counts true e.label.change e.label.word

def Rooted (R : Search.Roots Node) (pairs : Pairs) : Prop :=
  ∀ p ∈ R, (slot p.1, slot p.2) ∈ pairs

theorem no_ordinary {R : Search.Roots Node} {pairs : Pairs} (ok : I.Valid)
    (pack : Packed I false G g) (starts : Rooted R pairs) (clear : Clear g pairs) :
    ¬ Search.OrdinaryWitness Search.paper Bridge.frames R G := by
  rintro ⟨s, t, es, hp, path, low, id⟩
  obtain ⟨r, n, run, cost, counts⟩ := pack.walk ok path (Codes.initial ok)
  change endAt Frame.one es = Frame.one at id
  rw [id, ok.identity] at counts
  change r.Tracks 0 [] at counts
  change Search.cost es < (cap : Int) at low
  exact clear _ (starts _ hp) run (by omega) (counts.finish (by decide))

theorem no_many (ok : I.Valid) (pack : Packed I true G g) (closes : Packed I true C c)
    (clear : NoDouble g c) :
    ¬ Search.ManyWitness Search.paper Bridge.frames Bridge.accept G C := by
  rintro ⟨s, t, es, fs, a, b, low, id, pass⟩
  obtain ⟨q, n, left, price, qrep⟩ := pack.segment ok closes a (Codes.initial ok)
  obtain ⟨r, m, right, cost, counts⟩ := pack.segment ok closes b qrep
  change endAt Frame.one (es ++ fs) = Frame.one at id
  change pairTest (events true Frame.one (es ++ fs)) = true at pass
  rw [List.nil_append, ← events_append, ← end_append, id, ok.identity] at counts
  change Search.cost (es ++ fs) < (cap : Int) at low
  rw [Search.cost_append] at low
  exact clear left right (by omega) (counts.finish pass)

end Negami.Weights.Fast
