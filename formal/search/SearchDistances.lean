import SearchRelax

/-!
# Queue and full-scan distance algorithms

Both methods below start from a capped charge at every vertex. Their answers
satisfy all arc inequalities, never exceed the charges, and are attained by
walks. They therefore give exactly the same distance function. This includes
the case in which the queue initially lists vertices outside the graph.
-/

namespace Negami.Search.Relax

variable {V L : Type} {k : Scale} {G : Edges V L} {d f g : V → Int}
  {s t : State V} {n : Nat}

structure Solution (k : Scale) (G : Edges V L) (d f : V → Int) : Prop where
  bounded : Bounded k f
  seed : Below f d
  valid : Forward G f
  paths : Produced G d f

theorem Solution.greatest (sol : Solution k G d f) (ok : Forward G g) (le : Below g d) :
    Below g f := sol.paths.retains ok le

theorem Solution.unique (a : Solution k G d f) (b : Solution k G d g) : f = g := by
  funext x
  exact Int.le_antisymm (b.greatest a.valid a.seed x) (a.greatest b.valid b.seed x)

theorem Solution.path_le (sol : Solution k G d f) {x y : V} {es : Edges V L}
    (w : Walk G x y es) : f y ≤ d x + cost es := by
  have := w.forward sol.valid
  have := sol.seed x
  omega

theorem Solution.before (p : Progress k G s t) (sol : Solution k G t.dist f) :
    Solution k G s.dist f :=
  ⟨sol.bounded, sol.seed.trans p.decrease, sol.valid, p.paths.trans sol.paths⟩

theorem solved (h : Bounded k s.dist) (done : Settled G s) (empty : s.queue = []) :
    Solution k G s.dist s.dist :=
  ⟨h, .refl _, done.forward empty, .refl _ _⟩

variable [DecidableEq V]

def exits (G : Edges V L) (x : V) : Edges V L :=
  G.filter (fun a => decide (a.src = x))

def pop (k : Scale) (G : Edges V L) (d : V → Int) (x : V) (q : List V) : State V :=
  sweep k (exits G x) ⟨d, q⟩

/-- One pop processes precisely the outgoing edges of the selected vertex.
A destination with a smaller distance is either already pending or appended.
All other non-pending vertices retain their outgoing inequalities. -/
theorem pop_spec {x : V} {q : List V} (ok : Weights G)
    (h : Bounded k d) (ready : Settled G ⟨d, x :: q⟩) :
    Progress k G ⟨d, q⟩ (pop k G d x q) ∧
    Settled G (pop k G d x q) ∧
    energy G (pop k G d x q) < energy G ⟨d, x :: q⟩ := by
  have sub : ∀ a ∈ exits G x, a ∈ G := fun _ ha => (List.mem_filter.mp ha).1
  obtain ⟨p, done⟩ := sweep_spec (s := ⟨d, q⟩) ok sub h
  refine ⟨p, ?_, Nat.lt_of_le_of_lt p.energy_le ?_⟩
  · intro a ha away
    by_cases src : a.src = x
    · exact done a (List.mem_filter.mpr ⟨ha, decide_eq_true src⟩) away
    · have prev : a.src ∉ x :: q := by
        intro mem
        rcases List.mem_cons.mp mem with eq | wait
        · exact src eq
        · exact away (p.pending _ wait)
      unfold pop
      rw [p.unchanged _ away]
      exact Int.le_trans (p.decrease _) (ready a ha prev)
  · simp [energy]

def loop (k : Scale) (G : Edges V L) : Nat → State V → State V
  | 0, s => s
  | _ + 1, ⟨d, []⟩ => ⟨d, []⟩
  | n + 1, ⟨d, x :: q⟩ => loop k G n (pop k G d x q)

theorem loop_spec (ok : Weights G) (h : Bounded k s.dist) (ready : Settled G s)
    (fuel : energy G s ≤ n) :
    (loop k G n s).queue = [] ∧ Solution k G s.dist (loop k G n s).dist := by
  induction n generalizing s with
  | zero =>
    have empty : s.queue = [] := by
      apply List.length_eq_zero_iff.mp
      unfold energy at fuel
      omega
    exact ⟨empty, solved h ready empty⟩
  | succ n ih =>
    cases s with
    | mk d q =>
      cases q with
      | nil => exact ⟨rfl, solved h ready rfl⟩
      | cons x q =>
        obtain ⟨p, next, lt⟩ := pop_spec (d := d) ok h ready
        obtain ⟨empty, sol⟩ := ih p.bounded next (by omega)
        have stepSol := Solution.before p sol
        exact ⟨empty, stepSol⟩

def initial (k : Scale) (vertices : List V) (d : V → Int) : State V :=
  ⟨d, vertices.filter (fun x => decide (d x < k.cap))⟩

omit [DecidableEq V] in
theorem initial_settled {vertices : List V} (ok : Weights G) (h : Bounded k d)
    (covers : ∀ a ∈ G, a.src ∈ vertices) : Settled G (initial k vertices d) := by
  intro a ha away
  by_cases low : d a.src < k.cap
  · exact False.elim (away (List.mem_filter.mpr ⟨covers a ha, decide_eq_true low⟩))
  · have := h a.dst
    have := (ok a ha).2
    change d a.dst ≤ d a.src + a.price
    omega

def queued (k : Scale) (G : Edges V L) (vertices : List V) (d : V → Int) : V → Int :=
  let s := initial k vertices d
  (loop k G (energy G s) s).dist

theorem queued_spec {vertices : List V} (ok : Weights G) (h : Bounded k d)
    (covers : ∀ a ∈ G, a.src ∈ vertices) :
    Solution k G d (queued k G vertices d) :=
  (loop_spec ok h (initial_settled ok h covers) (Nat.le_refl _)).2

/-- It suffices to list the possible sources once. -/
def queue (k : Scale) (G : Edges V L) (d : V → Int) : V → Int :=
  queued k G (G.map Edge.src).eraseDups d

theorem queue_spec (ok : Weights G) (h : Bounded k d) : Solution k G d (queue k G d) :=
  queued_spec ok h (fun a ha => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-- The queue of a full scan starts empty. At its end, being nonempty is the
same as having recorded some improvement. Its contents need not be processed
individually because the next scan will visit every edge again. -/
def rounds (k : Scale) (G : Edges V L) : Nat → (V → Int) → V → Int
  | 0, d => d
  | n + 1, d =>
    let t := sweep k G ⟨d, []⟩
    if t.queue.isEmpty then t.dist else rounds k G n t.dist

theorem rounds_spec (ok : Weights G) (h : Bounded k d) (fuel : mass d G < n) :
    Solution k G d (rounds k G n d) := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    let t := sweep k G ⟨d, []⟩
    obtain ⟨p, done⟩ := sweep_spec (s := ⟨d, []⟩) ok (fun _ ha => ha) h
    rw [rounds]
    by_cases empty : t.queue.isEmpty = true
    · rw [ite_eq_left empty]
      exact (solved p.bounded done (List.isEmpty_iff.mp empty)).before p
    · rw [ite_eq_right empty]
      have len : 0 < t.queue.length := List.length_pos_iff.mpr
        (fun eq => empty (List.isEmpty_iff.mpr eq))
      have budget : mass t.dist G + t.queue.length ≤ mass d G + 0 := p.energy_le
      exact (ih p.bounded (show mass t.dist G < n by omega)).before p

def passes (k : Scale) (G : Edges V L) (d : V → Int) : V → Int :=
  rounds k G (mass d G + 1) d

theorem passes_spec (ok : Weights G) (h : Bounded k d) : Solution k G d (passes k G d) :=
  rounds_spec ok h (Nat.lt_succ_self _)

theorem queue_eq_passes (ok : Weights G) (h : Bounded k d) :
    queue k G d = passes k G d := (queue_spec ok h).unique (passes_spec ok h)

end Negami.Search.Relax
