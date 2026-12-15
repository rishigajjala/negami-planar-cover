import Expansion

/-!
The two selected intervals supply real segments in the unpruned
expanded graph, with their actual signed prices. A successful validation
of that graph therefore gives a lower bound on each eligible face.
-/

namespace Negami.Words.Bridge

open List

variable {V L α β : Type} [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}
    {s t : Site V} {es xs ys : List (Arc V L)} {e : Arc V L}
    {A B : Mask} {post : V → Bool} {G : Graph V L} {d : Costs V L}
    {k : Search.Scale} {p : V → Int}

theorem Recorded.sub (r : Recorded d post G es) (inc : xs ⊆ es) : Recorded d post G xs :=
  fun a ha => r a (inc ha)

theorem ordinary_walk (h : MaskRun Arc.common A es B 0) (route : Route s es t)
    (r : Recorded d post G es) :
    ∃ as, Search.Walk (expand post G 0) (s.vertex, s.frame.inv.mask A)
      (t.vertex, t.frame.inv.mask B) as ∧
      Search.cost as = Search.cost (es.map d.raw) ∧ Search.labels as = es.map entry := by
  induction es generalizing s A with
  | nil =>
    cases h
    cases route
    exact ⟨[], .nil _, rfl, rfl⟩
  | cons e es ih =>
    cases route with
    | cons tail =>
      generalize hn : 0 = n at h
      cases h with
      | @cons _ _ M i _ _ j st rest =>
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst i j
        obtain ⟨as, walk, cost, labels⟩ := ih rest tail
          (r.sub (fun _ h => mem_cons_of_mem _ h))
        obtain ⟨known, link⟩ := r e mem_cons_self
        have edge := move_mem known link (Arc.move st)
        refine ⟨_, .cons edge walk, ?_, ?_⟩
        · rw [Search.cost, map_cons, Search.cost, cost]
          rfl
        · unfold Search.labels at *
          rw [map_cons, map_cons, labels]
          rfl

theorem search_segment (h : Segment Arc.common A es B) (route : Route s es t)
    (r : Recorded d post G es) :
    ∃ as, Search.Segment (expand post G 0) (expand post G 1)
      (s.vertex, s.frame.inv.mask A) (t.vertex, t.frame.inv.mask B) as ∧
      Search.cost as = Search.cost (es.map d.raw) ∧ Search.labels as = es.map entry := by
  cases h with
  | close ordinary last =>
    rename_i M xs e
    obtain ⟨_, left, right⟩ := route.split
    cases right with
    | cons tail =>
      have same := Route.empty tail
      subst t
      obtain ⟨as, walk, cost, labels⟩ := ordinary_walk ordinary left
        (r.sub (subset_append_left _ _))
      obtain ⟨known, link⟩ := r e (mem_append_right xs mem_cons_self)
      have edge := move_mem known link (Arc.move last)
      refine ⟨_, .close walk edge, ?_, ?_⟩
      · rw [Search.cost_append, map_append, Search.cost_append, cost]
        rfl
      · rw [Search.labels_append, map_append, labels]
        rfl

/-- The abstract search receives a witness on the graph produced by
`expand`, for any number of occurrences and arbitrarily many periods.
Only the finite entries, with the extra multiplicities erased, reach the
search and comparison test. -/
theorem witness (face : Face es s marks group label) (r : Recorded d post G es)
    (low : Search.cost (es.map d.raw) < k.cap) :
    Search.ManyWitness k frames accept (expand post G 0) (expand post G 1) := by
  obtain ⟨xs, ys, zs, a, b, A, B, he, r₁, r₂, seg₁, seg₂⟩ := face.segments
  have cycle := r₁.append r₂
  have perm : es ~ ys ++ (zs ++ xs) := by
    rw [he, ← append_assoc ys]
    exact perm_append_comm
  have known := r.sub perm.symm.subset
  obtain ⟨as, w, cost₁, labels₁⟩ :=
    search_segment seg₁ r₁ (known.sub (subset_append_left _ _))
  obtain ⟨bs, ret, cost₂, labels₂⟩ :=
    search_segment seg₂ r₂ (known.sub (subset_append_right _ _))
  have labels : Search.labels (as ++ bs) = (ys ++ (zs ++ xs)).map entry := by
    simp only [Search.labels_append, labels₁, labels₂, map_append]
  refine ⟨_, _, as, bs, w, ret, ?_, ?_, ?_⟩
  · rw [Search.cost_append, cost₁, cost₂, map_append, Search.cost_append]
    rw [he, map_append, map_append, Search.cost_append, Search.cost_append] at low
    omega
  · rw [labels, finish_entries]
    exact cycle.identity
  · rw [labels, accept_entries]
    exact (face.tests perm cycle).2

variable [DecidableEq V]

abbrev Distances (V L : Type) := Search.Solver (Search.Layered (V × Mask)) (Entry L)

/-- The actual Boolean search functions of the `search` modules,
instantiated with six-bit masks, finite labels and the pair test. -/
def detect (k : Search.Scale) (post : V → Bool) (G : Graph V L) (p : V → Int)
    (solve : Distances V L) (dist : Search.Halves (V × Mask)) : Bool :=
  let lift := Search.Edge.reduce (V := V × Mask) (L := Entry L) (fun x => p x.1)
  Search.many k frames accept solve dist
    ((expand post G 0).map lift) ((expand post G 1).map lift)

theorem detects (face : Face es s marks group label) (r : Recorded d post G es)
    (ok : Search.priceCheck k post (G.map (Search.Edge.reduce p)) = true)
    (low : Search.cost (es.map d.raw) < k.cap)
    (solve : Distances V L) (dist : Search.Halves (V × Mask)) :
    detect k post G p solve dist = true :=
  (Search.many_raw_iff solve dist (fun x => p x.1)
    (expand_prices ok 0) (expand_prices ok 1)).mpr (witness face r low)

/-- Check the potential inequalities on unmasked arcs and the absence
of an accepted cheap walk on the expanded graph. -/
def validate (k : Search.Scale) (post : V → Bool) (G : Graph V L) (p : V → Int)
    (solve : Distances V L) (dist : Search.Halves (V × Mask)) : Bool :=
  Search.priceCheck k post (G.map (Search.Edge.reduce p)) && !detect k post G p solve dist

/-- Conditional face inequality on the original signed costs. -/
theorem bound {solve : Distances V L} {dist : Search.Halves (V × Mask)}
    (face : Face es s marks group label) (r : Recorded d post G es)
    (valid : validate k post G p solve dist = true) :
    k.cap ≤ Search.cost (es.map d.raw) := by
  obtain ⟨ok, no⟩ := (Bool.and_eq_true _ _).mp valid
  by_cases low : Search.cost (es.map d.raw) < k.cap
  · have yes := detects face r ok low solve dist
    rw [yes] at no
    contradiction
  · omega

end Negami.Words.Bridge
