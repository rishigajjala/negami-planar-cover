import Stars

/-!
A letter run records the unfinished interval as a list in reading order.
This extra order is temporary. Only its set of letters will reach the
finite mask transitions. The natural number counts closes.
-/

namespace Negami.Words

open List

def Missing (w : Word) : Prop := ∃ x : Letter, x ∉ w

structure Good (w : Word) : Prop where
  nodup : w.Nodup
  missing : Missing w

theorem good_empty : Good [] := ⟨nodup_nil, 0, by simp⟩

inductive Token : Word → Letter → Word → Nat → Prop
  | skip (x) : Token [] x [] 0
  | put {u x} (h : Good (u ++ [x])) : Token u x (u ++ [x]) 0
  | close {u x} (h : Perfect (u ++ [x])) : Token u x [] 1

inductive Read : Word → Word → Word → Nat → Prop
  | nil (u) : Read u [] u 0
  | cons {u x v i w z j} (step : Token u x v i) (tail : Read v w z j) :
      Read u (x :: w) z (i + j)

variable {u v w z a b : Word} {i j n : Nat}

theorem Read.good (h : Read u w v n) (hu : Good u) : Good v := by
  induction h with
  | nil => exact hu
  | cons step _ ih =>
    apply ih
    cases step with
    | skip => exact good_empty
    | put hp => exact hp
    | close => exact good_empty

theorem Read.append (ha : Read u a v i) (hb : Read v b z j) :
    Read u (a ++ b) z (i + j) := by
  induction ha with
  | nil => simpa using hb
  | cons step _ ih =>
    rw [Nat.add_assoc]
    exact .cons step (ih hb)

/-- In particular, runs can be cut at an arbitrary corner boundary. -/
theorem Read.split (h : Read u (a ++ b) v n) :
    ∃ m i j, Read u a m i ∧ Read m b v j ∧ n = i + j := by
  induction a generalizing u n with
  | nil => exact ⟨u, 0, n, .nil u, h, by simp⟩
  | cons x a ih =>
    cases h with
    | @cons _ _ y k _ _ t step tail =>
      obtain ⟨m, i, j, left, right, he⟩ := ih tail
      exact ⟨m, k + i, j, .cons step left, right, by omega⟩

theorem Read.skip (w : Word) : Read [] w [] 0 := by
  induction w with
  | nil => exact .nil []
  | cons x w ih => exact .cons (.skip x) ih

/-- Read one entire star, possibly resuming an already started star. -/
theorem Read.finish (h : Perfect (u ++ w)) (hw : w ≠ []) :
    Read u w [] 1 := by
  induction w generalizing u with
  | nil => contradiction
  | cons x w ih =>
    cases w with
    | nil => exact .cons (.close h) (.nil [])
    | cons y w =>
      have h' : Perfect ((u ++ [x]) ++ (y :: w)) := by simpa using h
      obtain ⟨dup, _, disj⟩ := nodup_append.mp h'.nodup
      have hm : Missing (u ++ [x]) := by
        refine ⟨y, fun hy => ?_⟩
        exact disj y hy y mem_cons_self rfl
      exact .cons (.put ⟨dup, hm⟩) (ih h' (by simp))

/-- With a nonempty initial state and no closes, the entire word must
extend the unfinished interval. -/
theorem Read.extend (h : Read u w v 0) (hu : u ≠ []) : v = u ++ w := by
  induction w generalizing u with
  | nil => cases h; simp
  | cons x w ih =>
    generalize hindex : 0 = k at h
    cases h with
    | @cons _ _ m i _ _ j step tail =>
      cases step with
      | skip => contradiction
      | put hp =>
        have hj : j = 0 := by omega
        subst j
        simpa using ih tail (by simp)
      | close => omega

/-- With empty initial state and no closes, exactly a suffix is kept. -/
theorem Read.suffix (h : Read [] w v 0) : ∃ p, w = p ++ v := by
  induction w with
  | nil => cases h; exact ⟨[], rfl⟩
  | cons x w ih =>
    generalize hindex : 0 = k at h
    cases h with
    | @cons _ _ m i _ _ j step tail =>
      cases step with
      | skip =>
        have hj : j = 0 := by omega
        subst j
        obtain ⟨p, hp⟩ := ih tail
        exact ⟨x :: p, by simp [hp]⟩
      | put hp =>
        have hj : j = 0 := by omega
        subst j
        have hv := tail.extend (by simp)
        exact ⟨[], by simp [hv]⟩
      | close => omega

/-- Factor at the first closing letter. -/
theorem Read.firstClose (h : Read u w v (n + 1)) :
    ∃ a x b m, w = (a ++ [x]) ++ b ∧ Read u a m 0 ∧
      Perfect (m ++ [x]) ∧ Read [] b v n := by
  induction w generalizing u with
  | nil => cases h
  | cons y w ih =>
    generalize hindex : n + 1 = k at h
    cases h with
    | @cons _ _ t i _ _ j step tail =>
      cases step with
      | skip =>
        have hj : j = n + 1 := by omega
        subst j
        obtain ⟨a, x, b, m, he, h₁, h₂, h₃⟩ := ih tail
        exact ⟨y :: a, x, b, m, by simp [he], .cons (.skip y) h₁, h₂, h₃⟩
      | put hp =>
        have hj : j = n + 1 := by omega
        subst j
        obtain ⟨a, x, b, m, he, h₁, h₂, h₃⟩ := ih tail
        exact ⟨y :: a, x, b, m, by simp [he], .cons (.put hp) h₁, h₂, h₃⟩
      | close hp =>
        have hj : j = n := by omega
        subst j
        exact ⟨[], y, w, u, rfl, .nil u, hp, tail⟩

/-- A corner cannot read a whole star starting from the empty state. -/
theorem Read.from_empty (h : Read [] w v n) (s : Sparse w) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨a, x, b, m, he, h₁, h₂, _⟩ := h.firstClose
    obtain ⟨p, hp⟩ := h₁.suffix
    have sub : m ++ [x] ⊆ w := by
      rw [he, hp, append_assoc p m]
      exact fun _ hi => mem_append_left b (mem_append_right p hi)
    exact False.elim ((s.sub sub).not_perfect h₂)

/-- There is a run on the original cut with exactly two closes. The cut
may lie in the middle of a selected interval, so its state need not be
empty. We impose no condition on the spacing of the two intervals. -/
theorem two_closes {α β : Type} [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}
    (nc : Noncrossing group marks) (stars : Stars group label marks)
    (many : ∃ x ∈ marks, ∃ y ∈ marks, group x ≠ group y) :
    ∃ u, Good u ∧ Read u (marks.map label) u 2 := by
  obtain ⟨g, k, p, a, s, l, b, r, rfl, hs, _, ha, hb⟩ := two_cyclic_blocks nc many
  have starA : Stars group label (a ++ (s ++ p)) := by
    rw [← append_assoc]
    exact stars.perm perm_append_comm
  have starB : Stars group label (b ++ (r ++ (a ++ l))) := by
    rw [← append_assoc]
    apply Stars.perm (w := (a ++ l) ++ (b ++ r)) _ perm_append_comm
    simpa only [hs, append_assoc] using starA
  have ra : Read [] (a.map label) [] 1 :=
    Read.finish (by simpa using starA.block ha) (by simp [ha.nonempty])
  have rb : Read [] (b.map label) [] 1 :=
    Read.finish (by simpa using starB.block hb) (by simp [hb.nonempty])
  have hwhole : Read [] ((a ++ s).map label ++ p.map label) [] 2 := by
    rw [← map_append, append_assoc, hs]
    simpa only [map_append, append_assoc] using
      ra.append ((Read.skip (l.map label)).append (rb.append (Read.skip (r.map label))))
  obtain ⟨m, i, j, left, right, he⟩ := hwhole.split
  refine ⟨m, left.good good_empty, ?_⟩
  rw [map_append, he, Nat.add_comm]
  exact right.append left

end Negami.Words
