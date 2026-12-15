import SearchPrune

/-!
# The initial graph in the two-close mode

A segment consists of ordinary steps and one final closing step. All distances
in this file are on the unlayered graph. The two preliminary passes give
bounds on the segment returning to the start, even if the cheapest segments
through the two boundaries have unrelated other endpoints. The resulting
ordinary and closing filters preserve both segments and all their labels.
-/

namespace Negami.Search

variable {V L : Type} {G C es fs : Edges V L} {s t : V} {k : Scale} {post : V → Bool}

def Boundary (C : Edges V L) (s : V) : Prop :=
  ∃ a ∈ C, a.dst = s

inductive Segment (G C : Edges V L) : V → V → Edges V L → Prop where
  | close {s : V} {as : Edges V L} {a : Edge V L}
      (first : Walk G s a.src as) (last : a ∈ C) : Segment G C s a.dst (as ++ [a])

theorem Segment.end_boundary (w : Segment G C s t es) : Boundary C t := by
  cases w with
  | @close _ a _ ha => exact ⟨a, ha, rfl⟩

theorem Segment.nonempty (w : Segment G C s t es) : es ≠ [] := by
  cases w
  simp

theorem Segment.reduce (w : Segment G C s t es) (p : V → Int) :
    Segment (G.map (Edge.reduce p)) (C.map (Edge.reduce p)) s t (es.map (Edge.reduce p)) := by
  cases w with
  | @close _ a first last =>
    rw [List.map_append, List.map_singleton]
    exact .close (a := Edge.reduce p a) (first.reduce p) (List.mem_map.mpr ⟨a, last, rfl⟩)

theorem Segment.telescope (w : Segment G C s t es) (p : V → Int) :
    cost (es.map (Edge.reduce p)) = cost es + p s - p t := by
  cases w with
  | @close _ a first last =>
    rw [List.map_append, cost_append, cost_append, first.telescope]
    simp only [List.map_singleton, cost, Edge.reduce]
    omega

/-- Preliminary forward and reverse distances, incoming segment bounds I,
and the final pair of ordinary distances f,b. The preliminary reverse distance
is J. Only the inequalities used by pruning are required. -/
structure Halves (V : Type) where
  first : Dists V
  into : V → Int
  final : Dists V

structure Halves.Valid (h : Halves V) (G C : Edges V L) : Prop where
  fwd : Forward G h.first.f
  rev : Reverse G h.first.b
  start : ∀ a ∈ C, h.first.f a.dst ≤ 0
  finish : ∀ a ∈ C, h.first.b a.src ≤ a.price
  enter : ∀ a ∈ C, h.into a.dst ≤ h.first.f a.src + a.price
  edges : h.final.OnEdges G
  source : ∀ a ∈ C, h.final.f a.dst ≤ h.into a.dst / 2
  goal : ∀ a ∈ C, h.final.b a.src ≤ a.price + h.first.b a.dst / 2

variable {h : Halves V}

theorem Segment.bounds (w : Segment G C t s fs) (good : h.Valid G C) (ht : Boundary C t) :
    h.into s ≤ cost fs ∧ h.first.b t ≤ cost fs := by
  obtain ⟨e, he, rfl⟩ := ht
  cases w with
  | @close _ a first last =>
    have := good.enter a last
    have := good.start e he
    have := good.finish a last
    have := first.forward good.fwd
    have := first.reverse good.rev
    rw [cost_append, cost, cost]
    omega

/-- Equation (5) with floor division on integers. -/
theorem Segment.halves (w : Segment G C t s fs) (good : h.Valid G C) (ht : Boundary C t) :
    h.into s / 2 + h.first.b t / 2 ≤ cost fs := by
  have := w.bounds good ht
  omega

def Halves.closes (h : Halves V) (k : Scale) (C : Edges V L) : Edges V L :=
  C.filter (fun a => decide (h.final.f a.src + a.price + h.first.b a.dst / 2 < k.cap))

theorem Segment.prune (w : Segment G C s t es) (ret : Segment G C t s fs)
    (good : h.Valid G C) (ok : Prices k post G) (low : cost es + cost fs < k.cap) :
    Segment (h.final.initial k G) (h.closes k C) s t es := by
  have other := ret.halves good w.end_boundary
  obtain ⟨e, he, hs⟩ := ret.end_boundary
  have source := good.source e he
  rw [hs] at source
  cases w with
  | @close _ a first last =>
    have := first.forward good.edges.fwd
    have := good.goal a last
    rw [cost_append, cost, cost] at low
    exact .close (first.initial good.edges ok (by omega))
      (List.mem_filter.mpr ⟨last, decide_eq_true (by omega)⟩)

/-!
A finite check makes the pruning theorem usable with arbitrary candidate
distances. Zero bounds are admissible when the prices are nonnegative.
-/

def Halves.check (h : Halves V) (G C : Edges V L) : Bool :=
  h.final.check [] G &&
  G.all (fun a => decide
    (h.first.f a.dst ≤ h.first.f a.src + a.price ∧
     h.first.b a.src ≤ a.price + h.first.b a.dst)) &&
  C.all (fun a => decide
    (h.first.f a.dst ≤ 0 ∧
     h.first.b a.src ≤ a.price ∧
     h.into a.dst ≤ h.first.f a.src + a.price ∧
     h.final.f a.dst ≤ h.into a.dst / 2 ∧
     h.final.b a.src ≤ a.price + h.first.b a.dst / 2))

theorem Halves.check_iff : h.check G C = true ↔ h.Valid G C := by
  simp only [Halves.check, Bool.and_eq_true, Dists.check_iff, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d, ord⟩, cl⟩
    exact ⟨fun a ha => (ord a ha).1, fun a ha => (ord a ha).2,
      fun a ha => (cl a ha).1, fun a ha => (cl a ha).2.1,
      fun a ha => (cl a ha).2.2.1, d.toOnEdges,
      fun a ha => (cl a ha).2.2.2.1, fun a ha => (cl a ha).2.2.2.2⟩
  · intro v
    exact ⟨⟨⟨v.edges, by simp⟩, fun a ha => ⟨v.fwd a ha, v.rev a ha⟩⟩,
      fun a ha => ⟨v.start a ha, v.finish a ha, v.enter a ha, v.source a ha, v.goal a ha⟩⟩

def Halves.zero (V : Type) : Halves V :=
  ⟨⟨fun _ => 0, fun _ => 0⟩, fun _ => 0, ⟨fun _ => 0, fun _ => 0⟩⟩

def Halves.checked (h : Halves V) (G C : Edges V L) : Halves V :=
  if h.check G C then h else Halves.zero V

theorem Halves.checked_eq (v : h.Valid G C) : h.checked G C = h := by
  simp [Halves.checked, check_iff.mpr v]

theorem Halves.checked_valid (h : Halves V) (ok : Prices k post G) (cl : Prices k post C) :
    (h.checked G C).Valid G C := by
  unfold checked
  split
  · next v => exact check_iff.mp v
  · have f : Forward G (fun _ => 0) := by
      intro a ha
      simpa using (ok a ha).nonneg
    have b : Reverse G (fun _ => 0) := by
      intro a ha
      simpa using (ok a ha).nonneg
    refine ⟨f, b, fun _ _ => Int.le_refl 0, fun a ha => (cl a ha).nonneg, ?_,
      ⟨f, b, fun _ _ => Int.le_refl 0⟩, ?_, ?_⟩
    · intro a ha
      simpa [zero] using (cl a ha).nonneg
    · intro a _
      simp [zero]
    · intro a ha
      simpa [zero] using (cl a ha).nonneg

theorem Segment.mono {H K : Edges V L} (w : Segment G C s t es)
    (ord : ∀ a ∈ G, a ∈ H) (cl : ∀ a ∈ C, a ∈ K) : Segment H K s t es := by
  cases w with
  | close first last => exact .close (first.mono ord) (cl _ last)

theorem Segment.cons {a : Edge V L} (w : Segment G C a.dst t es)
    (ha : a ∈ G) : Segment G C a.src t (a :: es) := by
  cases w with
  | close first last => exact .close (.cons ha first) last

theorem Segment.singleton {a : Edge V L} (ha : a ∈ C) : Segment G C a.src a.dst [a] :=
  .close (as := []) (.nil _) ha

end Negami.Search
