import SearchCore

/-!
# Distance bounds and endpoint bisection

All uses of distances need only the edge and seed inequalities at stability.
No hypothesis about finding exact shortest paths or matching endpoints in the
distance calculation is used. The solver may change at every recursive call.
-/

namespace Negami.Search

variable {V L : Type} {G H es : Edges V L} {s t : V} {k : Scale} {post : V → Bool}

def Forward (G : Edges V L) (f : V → Int) : Prop :=
  ∀ a ∈ G, f a.dst ≤ f a.src + a.price

def Reverse (G : Edges V L) (b : V → Int) : Prop :=
  ∀ a ∈ G, b a.src ≤ a.price + b a.dst

theorem Walk.forward (w : Walk G s t es) {f : V → Int} (hf : Forward G f) :
    f t ≤ f s + cost es := by
  induction w with
  | nil => simp [cost]
  | cons ha _ ih => have := hf _ ha; rw [cost]; omega

theorem Walk.reverse (w : Walk G s t es) {b : V → Int} (hb : Reverse G b) :
    b s ≤ cost es + b t := by
  induction w with
  | nil => simp [cost]
  | cons ha _ ih => have := hb _ ha; rw [cost]; omega

/-- What a leaf needs from the last reverse pass. Other goals may have been
included in the same calculation. -/
structure Back (G : Edges V L) (t : V) (b : V → Int) : Prop where
  rev : Reverse G b
  nonneg : ∀ a ∈ G, 0 ≤ b a.dst
  seed : b t ≤ 0

theorem Walk.back_bound (w : Walk G s t es) {b : V → Int} (good : Back G t b) :
    b s ≤ cost es := by
  have := w.reverse good.rev
  have := good.seed
  omega

structure Dists (V : Type) where
  f : V → Int
  b : V → Int

structure Dists.OnEdges (d : Dists V) (G : Edges V L) : Prop where
  fwd : Forward G d.f
  rev : Reverse G d.b
  nonneg : ∀ a ∈ G, 0 ≤ d.b a.dst

structure Dists.Valid (d : Dists V) (R : Roots V) (G : Edges V L)
    : Prop extends d.OnEdges G where
  seed : ∀ r ∈ R, d.f r.1 ≤ 0 ∧ d.b r.2 ≤ 0

variable {d : Dists V} {R : Roots V}

/-- Local certificate check. If it fails, zero bounds still give a sound,
possibly more expensive search on a nonnegative graph. -/
def Dists.check (d : Dists V) (R : Roots V) (G : Edges V L) : Bool :=
  R.all (fun r => decide (d.f r.1 ≤ 0 ∧ d.b r.2 ≤ 0)) &&
  G.all (fun a => decide
    (d.f a.dst ≤ d.f a.src + a.price ∧ d.b a.src ≤ a.price + d.b a.dst ∧ 0 ≤ d.b a.dst))

theorem Dists.check_iff : d.check R G = true ↔ d.Valid R G := by
  simp only [Dists.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨seed, h⟩
    exact ⟨⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2.1,
      fun a ha => (h a ha).2.2⟩, seed⟩
  · intro h
    exact ⟨h.seed, fun a ha => ⟨h.fwd a ha, h.rev a ha, h.nonneg a ha⟩⟩

def Dists.checked (d : Dists V) (R : Roots V) (G : Edges V L) : Dists V :=
  if d.check R G then d else ⟨fun _ => 0, fun _ => 0⟩

theorem Dists.checked_eq (h : d.Valid R G) : d.checked R G = d := by
  simp [Dists.checked, Dists.check_iff.mpr h]

theorem Dists.checked_valid (d : Dists V) (R : Roots V) (ok : Prices k post G) :
    (d.checked R G).Valid R G := by
  unfold checked
  split
  · next h => exact check_iff.mp h
  · refine ⟨⟨?_, ?_, fun _ _ => Int.le_refl 0⟩, fun _ _ => ⟨Int.le_refl 0, Int.le_refl 0⟩⟩
    · intro a ha; simpa using (ok a ha).nonneg
    · intro a ha; simpa using (ok a ha).nonneg

/-- Equation (4), used also after endpoint subdivision. -/
def Dists.live (d : Dists V) (k : Scale) (G : Edges V L) : Edges V L :=
  G.filter (fun a => decide (d.f a.src + a.price + d.b a.dst < k.cap))

/-- The two extra guards in the initial enumeration in masks.hpp.
The lower price of the bundled arc is checked before individual variants. -/
def Dists.initial (d : Dists V) (k : Scale) (G : Edges V L) : Edges V L :=
  G.filter (fun a => decide
    (d.f a.src + d.b a.src < k.cap ∧ a.lower < k.cap - d.f a.src ∧
     d.f a.src + a.price + d.b a.dst < k.cap))

def Dists.keep (d : Dists V) (k : Scale) (R : Roots V) : Roots V :=
  R.filter (fun r => decide (d.b r.1 < k.cap ∧ d.f r.2 < k.cap))

theorem Walk.prune (w : Walk G s t es) (h : d.OnEdges G)
    (low : d.f s + cost es + d.b t < k.cap)
    (pass : ∀ a ∈ G, d.f a.src + a.price + d.b a.dst < k.cap → a ∈ H) :
    Walk H s t es := by
  induction w with
  | nil => exact .nil _
  | @cons a _ _ ha tail ih =>
    rw [cost] at low
    have b := tail.reverse h.rev
    have f := h.fwd a ha
    exact .cons (pass a ha (by omega)) (ih (by omega))

theorem Walk.initial (w : Walk G s t es) (h : d.OnEdges G)
    (ok : Prices k post G) (low : d.f s + cost es + d.b t < k.cap) :
    Walk (d.initial k G) s t es := by
  apply w.prune h low
  intro a ha bound
  have := h.rev a ha
  have := h.nonneg a ha
  have := (ok a ha).1
  exact List.mem_filter.mpr ⟨ha, decide_eq_true (by omega)⟩

theorem Walk.live (w : Walk G s t es) (h : d.Valid R G) (hr : (s, t) ∈ R)
    (low : cost es < k.cap) : Walk (d.live k G) s t es := by
  have seed : d.f s ≤ 0 ∧ d.b t ≤ 0 := h.seed (s, t) hr
  exact w.prune h.toOnEdges (k := k) (by omega)
    (fun _ ha bound => List.mem_filter.mpr ⟨ha, decide_eq_true bound⟩)

theorem Walk.keep (w : Walk G s t es) (h : d.Valid R G) (hr : (s, t) ∈ R)
    (low : cost es < k.cap) : (s, t) ∈ d.keep k R := by
  have seed : d.f s ≤ 0 ∧ d.b t ≤ 0 := h.seed (s, t) hr
  have := w.forward h.fwd
  have := w.reverse h.rev
  exact List.mem_filter.mpr ⟨hr, decide_eq_true (show d.b s < k.cap ∧ d.f t < k.cap by omega)⟩

theorem Dists.Valid.back (h : d.Valid R G) (hr : (s,t) ∈ R) (k : Scale) :
    Back (d.live k G) t d.b :=
  ⟨fun a ha => h.rev a (List.mem_filter.mp ha).1,
   fun a ha => h.nonneg a (List.mem_filter.mp ha).1, (h.seed _ hr).2⟩

theorem Walk.edges_nonempty (w : Walk G s t es) (hne : es ≠ []) : G.isEmpty = false := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons ha _ =>
    cases G with
    | nil => simp at ha
    | cons => rfl

def touches [DecidableEq V] (G : Edges V L) (x : V) : Bool :=
  G.any fun a => decide (a.src = x ∨ a.dst = x)

def endpoints [DecidableEq V] (G : Edges V L) (R : Roots V) : Roots V :=
  R.filter (fun r => touches G r.1 && touches G r.2)

theorem Walk.nil_eq (w : Walk G s t []) : s = t := by
  cases w
  rfl

theorem Walk.endpoints [DecidableEq V] (w : Walk G s t es) (hne : es ≠ [])
    (hr : (s, t) ∈ R) : (s, t) ∈ endpoints G R := by
  have touchesBoth : touches G s = true ∧ touches G t = true := by
    clear hr
    induction w with
    | nil => exact False.elim (hne rfl)
    | @cons a _ as ha tail ih =>
      refine ⟨List.any_eq_true.mpr ⟨a, ha, decide_eq_true (.inl rfl)⟩, ?_⟩
      cases as with
      | nil =>
        rw [← tail.nil_eq]
        exact List.any_eq_true.mpr ⟨a, ha, decide_eq_true (.inr rfl)⟩
      | cons => exact (ih (by simp)).2
  exact List.mem_filter.mpr ⟨hr, (Bool.and_eq_true _ _).mpr touchesBoth⟩

abbrev Solver (V L : Type) := Roots V → Edges V L → Dists V
abbrev Leaf (V L : Type) := (V × V) → Edges V L → (V → Int) → Bool

/-- A true result means that a leaf detected a counterexample. Each child
receives the *whole* filtered edge list. A budget equal to the number of
initial pairs suffices, even if all pairs survive. -/
def divide (k : Scale) (solve : Solver V L) (leaf : Leaf V L) :
    Nat → Roots V → Edges V L → Bool
  | 0, _, _ => false
  | n + 1, pairs, arcs =>
    if arcs.isEmpty then false else
    let bounds := (solve pairs arcs).checked pairs arcs
    let keep := bounds.keep k pairs
    let live := bounds.live k arcs
    if keep.length ≤ 1 then keep.any (fun r => leaf r live bounds.b)
    else
      let i := keep.length / 2
      divide k solve leaf n (keep.take i) live || divide k solve leaf n (keep.drop i) live

/-- Every cheap witness reaches a singleton subproblem with the same steps.
In the leaf premise, only membership in the original graph, a surviving walk,
and reverse inequalities for the final pass may be used. -/
theorem divide_complete (solve : Solver V L) (leaf : Leaf V L)
    (ok : Prices k post H) (hne : es ≠ []) (low : cost es < k.cap)
    (detect : ∀ (A : Edges V L) (b : V → Int), (∀ a ∈ A, a ∈ H) →
      Walk A s t es → Back A t b → leaf (s, t) A b = true)
    {fuel : Nat} (size : R.length ≤ fuel) (sub : ∀ a ∈ G, a ∈ H)
    (hr : (s, t) ∈ R) (w : Walk G s t es) :
    divide k solve leaf fuel R G = true := by
  induction fuel generalizing R G with
  | zero =>
    have := List.length_pos_of_mem hr
    omega
  | succ n ih =>
    let D := (solve R G).checked R G
    let keep := D.keep k R
    let live := D.live k G
    have good : D.Valid R G := Dists.checked_valid _ _ (ok.mono sub)
    have hr' : (s, t) ∈ keep := w.keep good hr low
    have w' : Walk live s t es := w.live good hr low
    have sub' : ∀ a ∈ live, a ∈ H := fun a ha => sub a (List.mem_filter.mp ha).1
    have size' : keep.length ≤ R.length := List.length_filter_le _ _
    rw [divide, w.edges_nonempty hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases single : keep.length ≤ 1
    · rw [ite_eq_left single]
      exact List.any_eq_true.mpr ⟨(s, t), hr', detect live D.b sub' w' (good.back hr k)⟩
    · rw [ite_eq_right single, Bool.or_eq_true]
      let i := keep.length / 2
      have either : (s, t) ∈ keep.take i ++ keep.drop i := by
        rw [List.take_append_drop]; exact hr'
      rcases List.mem_append.mp either with left | right
      · have len : (keep.take i).length ≤ n := by rw [List.length_take]; unfold i; omega
        exact .inl (ih len sub' left w')
      · have len : (keep.drop i).length ≤ n := by rw [List.length_drop]; unfold i; omega
        exact .inr (ih len sub' right w')


/-- The inverse direction, retaining the actual reverse bounds seen in the
leaf. Used to turn any reported violation back into an unpruned witness. -/
def Reached (leaf : Leaf V L) (R : Roots V) (G : Edges V L) : Prop :=
  ∃ s t, (s, t) ∈ R ∧ ∃ A b, (∀ a ∈ A, a ∈ G) ∧ Back A t b ∧ leaf (s, t) A b = true

theorem Reached.mono {leaf : Leaf V L} {Q : Roots V}
    (h : Reached leaf R G) (roots : ∀ r ∈ R, r ∈ Q) (sub : ∀ a ∈ G, a ∈ H) :
    Reached leaf Q H := by
  obtain ⟨s, t, hr, A, b, incl, back, hit⟩ := h
  exact ⟨s, t, roots _ hr, A, b, fun a ha => sub a (incl a ha), back, hit⟩

theorem divide_sound {solve : Solver V L} {leaf : Leaf V L} {fuel : Nat}
    (ok : Prices k post G) (hit : divide k solve leaf fuel R G = true) : Reached leaf R G := by
  induction fuel generalizing R G with
  | zero => simp [divide] at hit
  | succ n ih =>
    let D := (solve R G).checked R G
    let keep := D.keep k R
    let live := D.live k G
    have good : D.Valid R G := Dists.checked_valid _ _ ok
    have sub : ∀ a ∈ live, a ∈ G := fun _ ha => (List.mem_filter.mp ha).1
    have roots : ∀ r ∈ keep, r ∈ R := fun _ hr => (List.mem_filter.mp hr).1
    rw [divide] at hit
    split at hit
    · contradiction
    · by_cases single : keep.length ≤ 1
      · rw [ite_eq_left single] at hit
        obtain ⟨⟨s,t⟩, hr, goal⟩ := List.any_eq_true.mp hit
        exact ⟨s, t, roots _ hr, live, D.b, sub, good.back (roots _ hr) k, goal⟩
      · rw [ite_eq_right single, Bool.or_eq_true] at hit
        rcases hit with left | right
        · exact (ih (ok.mono sub) left).mono (fun r hr => roots r (List.mem_of_mem_take hr)) sub
        · exact (ih (ok.mono sub) right).mono (fun r hr => roots r (List.mem_of_mem_drop hr)) sub

end Negami.Search
