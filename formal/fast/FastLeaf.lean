import FastCore

/-!
# Exact search at a single pair

Build an adjacency list in reusable space, and visit affordable prefixes.
A memo entry is inserted after its descendants have all been checked.
Hash collisions can only evict entries. An exhausted recursion budget
reports failure, so soundness requires no unproved bound on the depth.
-/

namespace Negami.Weights.Fast

abbrev Rows := Array (List Arc)

namespace Rows

@[inline] def out (xs : Rows) (u : Nat) : List Arc := xs[u]?.getD []

@[inline] def put (xs : Rows) (e : Arc) : Rows :=
  xs.setIfInBounds e.u (e :: out xs e.u)

def load (xs : Rows) (g : Graph) : Rows :=
  let emptyRows := g.foldl (fun a e => (a.setIfInBounds e.u []).setIfInBounds e.v []) xs
  g.foldl put emptyRows

def Covers (xs : Rows) (g : Graph) : Prop := ∀ e ∈ g, e ∈ out xs e.u

private theorem puts (xs : Rows) (es : List Arc) (e : Arc) (bound : e.u < xs.size)
    (mem : e ∈ es ∨ e ∈ out xs e.u) : e ∈ out (es.foldl put xs) e.u := by
  induction es generalizing xs with
  | nil => simpa using mem
  | cons a es ih =>
    rw [List.foldl_cons]
    apply ih
    · simpa [put] using bound
    rcases mem with (h | h)
    · rcases List.mem_cons.mp h with rfl | tail
      · exact Or.inr (by simp [out, put, bound])
      · exact Or.inl tail
    · right
      by_cases eq : a.u = e.u
      · simp [out, put, eq, bound] at h ⊢
        exact Or.inr h
      · simpa [out, put, eq] using h

private theorem clear_size (xs : Rows) (g : Graph) :
    (g.foldl (fun a e => (a.setIfInBounds e.u []).setIfInBounds e.v []) xs).size = xs.size :=
  Array.foldl_induction (as := g) (init := xs) (f := fun a e => (a.setIfInBounds e.u []).setIfInBounds e.v [])
    (fun _ a => a.size = xs.size) rfl (fun _ _ h => by simpa using h)

theorem covers (xs : Rows) (g : Graph) (bound : g.all (fun e => e.u < xs.size) = true) :
    Covers (load xs g) g := by
  intro e he
  have le := of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.mp bound) e he)
  unfold load
  rw [← Array.foldl_toList (f := put)]
  apply puts
  · rw [clear_size]
    exact le
  · exact Or.inl (by simpa using he)

end Rows

structure Saved where
  u : Nat
  q : State
  paid : Nat

abbrev Cache := Array (Option Saved)

namespace Cache

@[inline] def slot (u : Nat) (q : State) (size : Nat) : Nat :=
  (u * 314159 + q.frame * 271 + q.c0 * 3 + q.c1 * 11 + q.c2 * 43 +
    q.c3 * 53 + q.c4 * 97 + q.c5 * 179 + q.missed) % size

@[inline] def seen (m : Cache) (u : Nat) (q : State) (paid : Nat) : Bool :=
  match m[slot u q m.size]? with
  | some (some a) => decide (a.u = u ∧ a.paid ≤ paid ∧ a.q = q)
  | _ => false

@[inline] def save (m : Cache) (u : Nat) (q : State) (paid : Nat) : Cache :=
  m.setIfInBounds (slot u q m.size) (some ⟨u, q, paid⟩)

def Trusted (g : Graph) (t : Nat) (m : Cache) : Prop :=
  ∀ a : Saved, some a ∈ m → Safe g t a.u a.q a.paid

variable {g : Graph} {m : Cache} {t u paid : Nat} {q : State}

theorem empty (size : Nat) : Trusted g t (Array.replicate size none) := by
  intro a h
  simp at h

theorem hit (ok : Trusted g t m) (h : seen m u q paid = true) : Safe g t u q paid := by
  unfold seen at h
  split at h
  next a ha =>
    obtain ⟨rfl, le, rfl⟩ := of_decide_eq_true h
    exact Safe.more (ok _ (Array.mem_iff_getElem?.mpr ⟨_, ha⟩)) le
  next => contradiction

theorem remember (ok : Trusted g t m) (h : Safe g t u q paid) :
    Trusted g t (save m u q paid) := by
  intro a ha
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp ha
  rw [save, Array.getElem?_setIfInBounds] at hi
  split at hi
  · split at hi
    · cases hi
      exact h
    · contradiction
  · exact ok _ (Array.mem_iff_getElem?.mpr ⟨_, hi⟩)

end Cache

def visit (xs : Rows) (b : Dist) (t : Nat) :
    Nat → Nat → State → Nat → Cache → Option Cache
  | 0, _, _, _, _ => none
  | n+1, u, q, paid, m =>
    if cap ≤ paid + atD b u then some m
    else if Cache.seen m u q paid then some m
    else if u == t && q.finish then none
    else
      let result := (Rows.out xs u).foldlM (fun h e =>
        let next := paid + e.w
        if cap ≤ next + atD b e.v then some h
        else visit xs b t n e.v (q.step e.act) next h) m
      result.map (fun h => Cache.save h u q paid)

def Leads (g : Graph) (t : Nat) (b : Dist) : Prop :=
  ∀ {u q r n}, Run g u q t r n → atD b u ≤ n

variable {g : Graph} {xs : Rows} {b : Dist} {t u paid n : Nat} {q : State} {m m' : Cache}

theorem Leads.prune (lower : Leads g t b) (cut : cap ≤ paid + atD b u) :
    Safe g t u q paid := fun path low _ => by have := lower path; omega

private theorem checked_children (step : Cache → Arc → Option Cache) (done : Arc → Prop)
    (children : List Arc)
    (ih : ∀ e a a', step a e = some a' → Cache.Trusted g t a →
      Cache.Trusted g t a' ∧ done e)
    (out : children.foldlM step m = some m') (trusted : Cache.Trusted g t m) :
    Cache.Trusted g t m' ∧ ∀ e ∈ children, done e := by
  induction children generalizing m with
  | nil =>
    change some m = some m' at out
    cases out
    exact ⟨trusted, by simp⟩
  | cons e es rec =>
    rw [List.foldlM_cons] at out
    cases h : step m e with
    | none => simp [h] at out
    | some a =>
      obtain ⟨ok, first⟩ := ih e m a h trusted
      obtain ⟨last, tail⟩ := rec (m := a) (by simpa [h] using out) ok
      exact ⟨last, fun f hf => (List.mem_cons.mp hf).elim (fun eq => eq ▸ first) (tail f)⟩

theorem visit_sound (cover : Rows.Covers xs g) (lower : Leads g t b)
    (success : visit xs b t n u q paid m = some m') (trusted : Cache.Trusted g t m) :
    Cache.Trusted g t m' ∧ Safe g t u q paid := by
  induction n generalizing u q paid m m' with
  | zero => contradiction
  | succ n ih =>
    rw [visit] at success
    split at success
    · cases success
      exact ⟨trusted, lower.prune (by assumption)⟩
    split at success
    · cases success
      exact ⟨trusted, Cache.hit trusted (by assumption)⟩
    split at success
    · contradiction
    next notDone =>
      obtain ⟨out, checked, rfl⟩ := Option.map_eq_some_iff.mp success
      have child := checked_children (g := g) (t := t)
        (done := fun e => Safe g t e.v (q.step e.act) (paid + e.w))
        _ (Rows.out xs u) (m := m) (m' := out) (by
          intro e a a' h ok
          dsimp only at h
          split at h
          · cases h
            exact ⟨ok, lower.prune (by assumption)⟩
          · exact ih h ok) checked trusted
      have safe : Safe g t u q paid := by
        intro r c path low accept
        cases path with
        | nil => simp [accept] at notDone
        | cons he tail => exact child.2 _ (cover _ he) tail (by omega) accept
      exact ⟨Cache.remember child.1 safe, safe⟩

end Negami.Weights.Fast
