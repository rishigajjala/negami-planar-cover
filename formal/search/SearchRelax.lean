import SearchPrune

/-!
# Relaxing capped distances

The queue and the complete-pass algorithm are built from the same one-edge
operation. At a vertex not waiting to be processed, every outgoing inequality
already holds. A strict improvement queues the destination if necessary.

For a termination measure we can sum the distances at the destinations of
all listed edges, with multiplicity, and add the queue length. A successful
relaxation reduces the sum by at least one and adds at most one queue item.
Thus each pop, including one without any improvements, costs at least one
unit of the measure. The proof also shows that the result is the greatest
feasible system below the initial charges.
-/

namespace Negami.Search.Relax

variable {V L : Type} {k : Scale} {post : V → Bool}
  {G A : Edges V L} {a : Edge V L} {d f g : V → Int}

def Bounded (k : Scale) (d : V → Int) : Prop := ∀ x, 0 ≤ d x ∧ d x ≤ k.cap

def Below (f g : V → Int) : Prop := ∀ x, f x ≤ g x

theorem Below.refl (f : V → Int) : Below f f := fun _ => Int.le_refl _

theorem Below.trans (h : Below d f) (j : Below f g) : Below d g :=
  fun x => Int.le_trans (h x) (j x)

/-- Also applies to a reversed graph, where the price is still nonnegative
even though the roles of angle and link sources have switched. -/
def Weights (G : Edges V L) : Prop :=
  ∀ a ∈ G, a.lower ≤ a.price ∧ 0 ≤ a.price

theorem weights (ok : Prices k post G) : Weights G :=
  fun a ha => ⟨(ok a ha).1, (ok a ha).nonneg⟩

/-- The bundled-price guard used while generating neighbors never skips an
improvement. A pass over every arc can omit the guard. -/
theorem guard_iff (lo : a.lower ≤ a.price) (bound : Bounded k d) :
    (a.lower < k.cap - d a.src ∧ d a.src + a.price < d a.dst) ↔
      d a.src + a.price < d a.dst := by
  have := bound a.dst
  omega

def mass (d : V → Int) : Edges V L → Nat
  | [] => 0
  | e :: es => (d e.dst).toNat + mass d es

theorem mass_mono (G : Edges V L) (h : Below f g) : mass f G ≤ mass g G := by
  induction G with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have := h e.dst
    rw [mass, mass]
    omega

theorem mass_lt (ha : a ∈ G) (h : Below f g) (lt : f a.dst < g a.dst)
    (nn : 0 ≤ f a.dst) : mass f G < mass g G := by
  induction G with
  | nil => simp at ha
  | cons e es ih =>
    have := h e.dst
    rw [mass, mass]
    rcases List.mem_cons.mp ha with rfl | mem
    · have := mass_mono es h
      omega
    · have := ih mem
      omega

structure State (V : Type) where
  dist : V → Int
  queue : List V

def energy (G : Edges V L) (s : State V) : Nat :=
  mass s.dist G + s.queue.length

def Settled (A : Edges V L) (s : State V) : Prop :=
  ∀ a ∈ A, a.src ∉ s.queue → s.dist a.dst ≤ s.dist a.src + a.price

variable {s t u : State V}

theorem Settled.forward (h : Settled G s) (empty : s.queue = []) : Forward G s.dist :=
  fun a ha => h a ha (by simp [empty])

/-- Every entry, including a capped entry, comes from an actual path starting
with one of the original charges. Empty paths handle untouched entries. -/
def Produced (G : Edges V L) (d f : V → Int) : Prop :=
  ∀ y, ∃ x es, Walk G x y es ∧ d x + cost es = f y

theorem Produced.refl (G : Edges V L) (d : V → Int) : Produced G d d :=
  fun y => ⟨y, [], .nil _, by simp [cost]⟩

theorem Produced.trans (h : Produced G d f) (j : Produced G f g) : Produced G d g := by
  intro y
  obtain ⟨x, as, tail, c⟩ := j y
  obtain ⟨z, bs, part, b⟩ := h x
  exact ⟨z, _, part.append tail, by rw [cost_append]; omega⟩

theorem Produced.retains (h : Produced G d f) (ok : Forward G g)
    (le : Below g d) : Below g f := by
  intro y
  obtain ⟨x, as, path, c⟩ := h y
  have := path.forward ok
  have := le x
  omega

structure Progress (k : Scale) (G : Edges V L) (s t : State V) : Prop where
  bounded : Bounded k t.dist
  decrease : Below t.dist s.dist
  pending : ∀ x ∈ s.queue, x ∈ t.queue
  unchanged : ∀ x, x ∉ t.queue → t.dist x = s.dist x
  energy_le : energy G t ≤ energy G s
  paths : Produced G s.dist t.dist

theorem Progress.refl (h : Bounded k s.dist) : Progress k G s s :=
  ⟨h, Below.refl _, fun _ hx => hx, fun _ _ => rfl, Nat.le_refl _, .refl _ _⟩

theorem Progress.trans (h : Progress k G s t) (j : Progress k G t u) : Progress k G s u :=
  ⟨j.bounded, j.decrease.trans h.decrease,
   fun x hx => j.pending x (h.pending x hx),
   fun x hx => (j.unchanged x hx).trans (h.unchanged x (fun h' => hx (j.pending x h'))),
   Nat.le_trans j.energy_le h.energy_le,
   h.paths.trans j.paths⟩

theorem Progress.settled (h : Progress k G s t) (ready : Settled A s) : Settled A t := by
  intro a ha away
  rw [h.unchanged a.src away]
  exact Int.le_trans (h.decrease _) (ready a ha (fun hx => away (h.pending _ hx)))

variable [DecidableEq V]

def activate (q : List V) (x : V) : List V :=
  if x ∈ q then q else q ++ [x]

theorem activate_mem (q : List V) (x : V) : x ∈ activate q x := by
  unfold activate
  split <;> simp_all

theorem activate_subset (q : List V) (x : V) : q ⊆ activate q x := by
  intro y hy
  unfold activate
  split <;> simp [hy]

theorem activate_length (q : List V) (x : V) : (activate q x).length ≤ q.length + 1 := by
  unfold activate
  split <;> simp

def improve (s : State V) (a : Edge V L) : State V :=
  ⟨fun x => if x = a.dst then s.dist a.src + a.price else s.dist x, activate s.queue a.dst⟩

def step (k : Scale) (s : State V) (a : Edge V L) : State V :=
  if a.lower < k.cap - s.dist a.src ∧ s.dist a.src + a.price < s.dist a.dst then
    improve s a
  else s

theorem step_eq (ok : Weights G) (ha : a ∈ G) (h : Bounded k s.dist) :
    step k s a = if s.dist a.src + a.price < s.dist a.dst then improve s a else s := by
  simp only [step, guard_iff (ok a ha).1 h]

theorem improve_progress (ok : Weights G) (ha : a ∈ G) (h : Bounded k s.dist)
    (lt : s.dist a.src + a.price < s.dist a.dst) :
    Progress k G s (improve s a) := by
  have nn : 0 ≤ s.dist a.src + a.price := Int.add_nonneg (h _).1 (ok a ha).2
  have dec : Below (improve s a).dist s.dist := by
    intro x
    by_cases eq : x = a.dst
    · subst x
      simpa [improve] using Int.le_of_lt lt
    · simp [improve, eq]
  refine ⟨?_, dec, fun _ hx => activate_subset s.queue a.dst hx, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, Int.le_trans (dec x) (h _).2⟩
    by_cases eq : x = a.dst
    · simpa [improve, eq] using nn
    · simpa [improve, eq] using (h x).1
  · intro x hx
    have away : x ≠ a.dst := fun eq => hx (eq ▸ activate_mem s.queue a.dst)
    simp [improve, away]
  · have lt' := mass_lt ha dec (by simpa [improve] using lt) (by simpa [improve] using nn)
    have len : (improve s a).queue.length ≤ s.queue.length + 1 := activate_length _ _
    unfold energy
    omega
  · intro x
    by_cases eq : x = a.dst
    · subst x
      exact ⟨a.src, [a], .cons ha (.nil _), by simp [improve, cost]⟩
    · exact ⟨x, [], .nil _, by simp [improve, eq, cost]⟩

theorem step_spec (ok : Weights G) (ha : a ∈ G) (h : Bounded k s.dist) :
    Progress k G s (step k s a) ∧ Settled [a] (step k s a) := by
  rw [step_eq ok ha h]
  split
  · next lt =>
    have p := improve_progress ok ha h lt
    refine ⟨p, ?_⟩
    intro e he away
    obtain rfl := List.mem_singleton.mp he
    rw [p.unchanged _ away]
    simp [improve]
  · next no =>
    refine ⟨.refl h, ?_⟩
    intro e he _
    obtain rfl := List.mem_singleton.mp he
    omega

def sweep (k : Scale) : Edges V L → State V → State V
  | [], s => s
  | a :: as, s => sweep k as (step k s a)

theorem sweep_spec (ok : Weights G) (sub : ∀ a ∈ A, a ∈ G) (h : Bounded k s.dist) :
    Progress k G s (sweep k A s) ∧ Settled A (sweep k A s) := by
  induction A generalizing s with
  | nil => exact ⟨.refl h, by simp [Settled]⟩
  | cons a as ih =>
    obtain ⟨p, done⟩ := step_spec ok (sub a List.mem_cons_self) h
    obtain ⟨p', done'⟩ := ih (fun e he => sub e (List.mem_cons_of_mem _ he)) p.bounded
    refine ⟨p.trans p', ?_⟩
    intro e he away
    rcases List.mem_cons.mp he with rfl | mem
    · exact p'.settled done _ List.mem_cons_self away
    · exact done' e mem away

end Negami.Search.Relax
