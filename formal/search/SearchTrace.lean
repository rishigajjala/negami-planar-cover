import SearchPrune

/-!
# Frame tracking with full path history

A frame state can be a permutation index. Its transition is multiplication
on the right by the change specified in the step label. No group axioms are
needed for the search. The history records the incoming frame at each step.
The acceptance test in the two-close mode may inspect the entire history.
-/

namespace Negami.Search

structure Frames (P L : Type) where
  identity : P
  step : P → L → P

abbrev Trail (P L : Type) := List (L × P)

variable {V P L : Type}

namespace Frames

def finish (F : Frames P L) (p : P) : List L → P
  | [] => p
  | x :: xs => F.finish (F.step p x) xs

def read (F : Frames P L) (p : P) : List L → Trail P L
  | [] => []
  | x :: xs => (x, p) :: F.read (F.step p x) xs

theorem finish_append (F : Frames P L) (p : P) (xs ys : List L) :
    F.finish p (xs ++ ys) = F.finish (F.finish p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [finish, ih]

theorem read_append (F : Frames P L) (p : P) (xs ys : List L) :
    F.read p (xs ++ ys) = F.read p xs ++ F.read (F.finish p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [finish, read, ih]

end Frames

namespace Trace

variable [DecidableEq V] [DecidableEq P]

/-- The non-memoized leaf search. A positive result represents a violation.
Fuel counts remaining arcs, with a goal test also at depth zero. -/
def dfs (k : Scale) (F : Frames P L) (pass : Trail P L → Bool)
    (A : Edges V L) (t : V) (b : V → Int) : Nat → V → P → Int → Trail P L → Bool
  | 0, x, p, _, path =>
    if x = t ∧ p = F.identity then pass path else false
  | n + 1, x, p, spent, path =>
    if x = t ∧ p = F.identity then pass path else
    A.any (fun a => decide (a.src = x ∧ spent + a.price + b a.dst < k.cap) &&
      dfs k F pass A t b n a.dst (F.step p a.label) (spent + a.price) (path ++ [(a.label, p)]))

def leaf (k : Scale) (F : Frames P L) (pass : Trail P L → Bool) : Leaf V L :=
  fun r A b => dfs k F pass A r.2 b 71 r.1 F.identity 0 []

variable {k : Scale} {post : V → Bool} {F : Frames P L} {pass : Trail P L → Bool}
  {A es : Edges V L} {s t : V} {b : V → Int} {n : Nat}
  {p : P} {spent : Int} {path : Trail P L}

/-- Stopping at the identity return loses nothing because layer two is a sink. -/
theorem complete (ok : Prices k post A) (back : Back A t b)
    (sink : ∀ a ∈ A, a.src ≠ t)
    (w : Walk A s t es) (room : Room k post s spent n) (low : spent + cost es < k.cap)
    (id : F.finish p (labels es) = F.identity)
    (good : pass (path ++ F.read p (labels es)) = true) :
    dfs k F pass A t b n s p spent path = true := by
  induction w generalizing n p spent path with
  | nil =>
    change p = F.identity at id
    change pass (path ++ []) = true at good
    cases n <;> simpa [dfs, id] using good
  | @cons a _ as ha tail ih =>
    have bound := tail.back_bound back
    rw [cost] at low
    change F.finish (F.step p a.label) (labels as) = F.identity at id
    change pass (path ++ (a.label, p) :: F.read (F.step p a.label) (labels as)) = true at good
    cases n with
    | zero =>
      have := room.stop (ok a ha)
      have := tail.nonneg ok
      omega
    | succ n =>
      rw [dfs, ite_eq_right (fun he => sink a ha he.1)]
      refine List.any_eq_true.mpr ⟨a, ha, (Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true ⟨rfl, by omega⟩, ?_⟩⟩
      exact ih back sink (room.next (ok a ha)) (by omega) id (by simpa using good)

theorem leaf_complete (ok : Prices k post A) (back : Back A t b)
    (sink : ∀ a ∈ A, a.src ≠ t) (w : Walk A s t es) (low : cost es < k.cap)
    (id : F.finish F.identity (labels es) = F.identity)
    (good : pass (F.read F.identity (labels es)) = true) :
    leaf k F pass (s, t) A b = true :=
  complete ok back sink w (room_start k post s) (by omega) id good

/-- A detection gives a concrete cheap witness, including its entire history.
This direction needs neither alternation nor a sink assumption. -/
theorem sound (back : Back A t b) (low : spent < k.cap)
    (hit : dfs k F pass A t b n s p spent path = true) :
    ∃ es, Walk A s t es ∧ spent + cost es < k.cap ∧
      F.finish p (labels es) = F.identity ∧ pass (path ++ F.read p (labels es)) = true := by
  induction n generalizing s p spent path with
  | zero =>
    rw [dfs] at hit
    split at hit
    · next done =>
      obtain ⟨rfl, rfl⟩ := done
      exact ⟨[], .nil _, by simp [cost, low], rfl, by simpa [labels, Frames.read] using hit⟩
    · contradiction
  | succ n ih =>
    rw [dfs] at hit
    split at hit
    · next done =>
      obtain ⟨rfl, rfl⟩ := done
      exact ⟨[], .nil _, by simp [cost, low], rfl, by simpa [labels, Frames.read] using hit⟩
    · obtain ⟨a, ha, part⟩ := List.any_eq_true.mp hit
      obtain ⟨guard, child⟩ := (Bool.and_eq_true _ _).mp part
      obtain ⟨rfl, within⟩ := of_decide_eq_true guard
      have := back.nonneg a ha
      obtain ⟨as, w, cheap, id, ok⟩ := ih (by omega) child
      exact ⟨a :: as, .cons ha w, by rw [cost]; omega, id,
        by simpa [labels, Frames.read] using ok⟩

end Trace

end Negami.Search
