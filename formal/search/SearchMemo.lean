import SearchTrace

/-!
# Memoizing by vertex and frame

The table is updated *before* recursion. To cover visits that encounter a
still-active prefix, we reason about the final table of a traversal reporting
no violation. Every entry strictly improved by a completed traversal satisfies
all outgoing relaxation inequalities in its final table. Entries inherited
unchanged from its caller carry no such obligation yet. At the outermost
return this proves closure for every entry below the cap.
-/

namespace Negami.Search.Memo

abbrev Table (V P : Type) := V → P → Int
abbrev Visit (V P : Type) := V → P → Int → Table V P → Option (Table V P)

variable {V P L : Type} {k : Scale} {post : V → Bool} {F : Frames P L}
  {A es : Edges V L} {s t : V} {b : V → Int} {n : Nat}
  {p : P} {spent : Int} {T U W : Table V P}

def Decreases (T U : Table V P) : Prop :=
  ∀ x q, U x q ≤ T x q

def Covered (k : Scale) (F : Frames P L) (b : V → Int)
    (s : V) (p : P) (spent : Int) (es : Edges V L) (U : Table V P) : Prop :=
  ∀ a ∈ es, a.src = s → spent + a.price + b a.dst < k.cap →
    U a.dst (F.step p a.label) ≤ spent + a.price

theorem Covered.mono (h : Covered k F b s p spent es T) (d : Decreases T U) :
    Covered k F b s p spent es U := by
  intro a ha src low
  exact Int.le_trans (d _ _) (h a ha src low)

structure Extension (k : Scale) (F : Frames P L) (A : Edges V L) (t : V) (b : V → Int)
    (T U : Table V P) : Prop where
  decrease : Decreases T U
  expanded : ∀ x q, U x q < T x q →
    ¬(x = t ∧ q = F.identity) ∧ Covered k F b x q (U x q) A U

theorem Extension.refl : Extension k F A t b T T := by
  exact ⟨fun _ _ => Int.le_refl _, fun _ _ h => False.elim (Int.lt_irrefl _ h)⟩

theorem Extension.trans (h : Extension k F A t b T U) (j : Extension k F A t b U W) :
    Extension k F A t b T W := by
  refine ⟨fun x q => Int.le_trans (j.decrease x q) (h.decrease x q), ?_⟩
  intro x q less
  by_cases lt : W x q < U x q
  · exact j.expanded x q lt
  · have := j.decrease x q
    have eq : W x q = U x q := by omega
    obtain ⟨no, covered⟩ := h.expanded x q (by omega)
    rw [eq]
    exact ⟨no, covered.mono j.decrease⟩

variable [DecidableEq V] [DecidableEq P]

def write (T : Table V P) (s : V) (p : P) (spent : Int) : Table V P :=
  fun x q => if x = s ∧ q = p then spent else T x q

theorem Extension.enter
    (no : ¬(s = t ∧ p = F.identity)) (less : spent < T s p)
    (e : Extension k F A t b (write T s p spent) U)
    (done : Covered k F b s p spent A U) :
    Extension k F A t b T U ∧ U s p ≤ spent := by
  have dec : ∀ x q, write T s p spent x q ≤ T x q := by
    intro x q
    unfold write
    split
    · next eq =>
      obtain ⟨rfl, rfl⟩ := eq
      omega
    · exact Int.le_refl _
  refine ⟨⟨fun x q => Int.le_trans (e.decrease x q) (dec x q), ?_⟩,
    by simpa [write] using e.decrease s p⟩
  intro x q h
  by_cases hit : U x q < write T s p spent x q
  · exact e.expanded x q hit
  · have := e.decrease x q
    by_cases here : x = s ∧ q = p
    · obtain ⟨rfl, rfl⟩ := here
      simp only [write, and_self, ↓reduceIte] at hit this
      have eq : U x q = spent := by omega
      rw [eq]
      exact ⟨no, done⟩
    · simp [write, here] at hit
      omega

/-- A failed search returns the updated table. A found violation short-circuits
all pending traversals via Option.none. -/
def scan (k : Scale) (F : Frames P L) (b : V → Int)
    (s : V) (p : P) (spent : Int) (child : Visit V P) : Edges V L → Table V P → Option (Table V P)
  | [], T => some T
  | a :: as, T =>
    if a.src = s ∧ spent + a.price + b a.dst < k.cap then
      (child a.dst (F.step p a.label) (spent + a.price) T).bind (scan k F b s p spent child as)
    else scan k F b s p spent child as T

def dfs (k : Scale) (F : Frames P L) (A : Edges V L) (t : V) (b : V → Int) :
    Nat → Visit V P
  | n, x, q, c, T =>
    if x = t ∧ q = F.identity then none
    else if T x q ≤ c then some T
    else
      let U := write T x q c
      match n with
      | 0 => some U
      | m + 1 => scan k F b x q c (dfs k F A t b m) A U

def leaf (k : Scale) (F : Frames P L) : Leaf V L :=
  fun r A b => (dfs k F A r.2 b 71 r.1 F.identity 0 (fun _ _ => k.cap)).isNone

omit [DecidableEq P] in
theorem scan_closed {child : Visit V P}
    (sub : ∀ a ∈ es, a ∈ A)
    (rec : ∀ a ∈ A, a.src = s → spent + a.price + b a.dst < k.cap →
      ∀ X Y, child a.dst (F.step p a.label) (spent + a.price) X = some Y →
        Extension k F A t b X Y ∧ Y a.dst (F.step p a.label) ≤ spent + a.price)
    (out : scan k F b s p spent child es T = some U) :
    Extension k F A t b T U ∧ Covered k F b s p spent es U := by
  induction es generalizing T with
  | nil =>
    simp [scan] at out
    subst T
    exact ⟨.refl, by simp [Covered]⟩
  | cons a as ih =>
    have sub' : ∀ e ∈ as, e ∈ A := fun e he => sub e (List.mem_cons_of_mem _ he)
    rw [scan] at out
    split at out
    · next take =>
      cases call : child a.dst (F.step p a.label) (spent + a.price) T with
      | none => simp [call] at out
      | some X =>
        simp only [call, Option.bind_some] at out
        obtain ⟨ex, le⟩ := rec a (sub a List.mem_cons_self) take.1 take.2 T X call
        obtain ⟨ex', covered⟩ := ih sub' out
        refine ⟨ex.trans ex', ?_⟩
        intro e he src low
        rcases List.mem_cons.mp he with rfl | mem
        · exact Int.le_trans (ex'.decrease _ _) le
        · exact covered e mem src low
    · next skip =>
      obtain ⟨ex, covered⟩ := ih sub' out
      refine ⟨ex, ?_⟩
      intro e he src low
      rcases List.mem_cons.mp he with rfl | mem
      · exact False.elim (skip ⟨src, low⟩)
      · exact covered e mem src low

theorem dfs_closed (ok : Prices k post A) (back : Back A t b)
    (room : Room k post s spent n) (out : dfs k F A t b n s p spent T = some U) :
    Extension k F A t b T U ∧ U s p ≤ spent := by
  induction n generalizing s p spent T U with
  | zero =>
    rw [dfs] at out
    split at out
    · contradiction
    · next no =>
      split at out
      · next prior => cases out; exact ⟨.refl, prior⟩
      · next improve =>
        cases out
        apply Extension.enter no (by omega) .refl
        intro a ha src gate
        subst s
        have := room.stop (ok a ha)
        have := back.nonneg a ha
        omega
  | succ n ih =>
    rw [dfs] at out
    split at out
    · contradiction
    · next no =>
      split at out
      · next prior => cases out; exact ⟨.refl, prior⟩
      · next improve =>
        apply Extension.enter no (by omega)
        · exact (scan_closed (t := t) (fun _ ha => ha)
            (fun a ha src _ X Y call => ih (by subst s; exact room.next (ok a ha)) call) out).1
        · exact (scan_closed (t := t) (fun _ ha => ha)
            (fun a ha src _ X Y call => ih (by subst s; exact room.next (ok a ha)) call) out).2

omit [DecidableEq V] [DecidableEq P] in
/-- Follow a purported witness through the final memo table. On each step,
the final entry of the successor is at most the current entry plus the price,
even when the search reached the state by some different prefix. -/
theorem Extension.excludes (closed : Extension k F A t b (fun _ _ => k.cap) T)
    (ok : Prices k post A) (back : Back A t b) (w : Walk A s t es)
    (low : T s p + cost es < k.cap) (id : F.finish p (labels es) = F.identity) : False := by
  induction w generalizing p with
  | nil =>
    rw [cost] at low
    exact (closed.expanded _ p (by omega)).1 ⟨rfl, id⟩
  | @cons a _ as ha tail ih =>
    rw [cost] at low
    have := tail.back_bound back
    have := tail.nonneg ok
    have := (ok a ha).nonneg
    have cov := (closed.expanded a.src p (by omega)).2
    have := cov a ha rfl (by omega)
    exact ih closed back (p := F.step p a.label) (by omega) id

theorem leaf_complete (ok : Prices k post A) (back : Back A t b)
    (w : Walk A s t es) (low : cost es < k.cap)
    (id : F.finish F.identity (labels es) = F.identity) :
    leaf k F (s, t) A b = true := by
  unfold leaf
  dsimp only
  cases out : dfs k F A t b 71 s F.identity 0 (fun _ _ => k.cap) with
  | none => rfl
  | some U =>
    obtain ⟨closed, le⟩ := dfs_closed ok back (room_start k post s) out
    exact False.elim (closed.excludes ok back w (by omega) id)

omit [DecidableEq P] in
theorem scan_hit {child : Visit V P} (hit : scan k F b s p spent child es T = none) :
    ∃ a ∈ es, a.src = s ∧ spent + a.price + b a.dst < k.cap ∧
      ∃ X, child a.dst (F.step p a.label) (spent + a.price) X = none := by
  induction es generalizing T with
  | nil => simp [scan] at hit
  | cons a as ih =>
    have tail (X : Table V P) (out : scan k F b s p spent child as X = none) :
        ∃ e ∈ a :: as, e.src = s ∧ spent + e.price + b e.dst < k.cap ∧
          ∃ Y, child e.dst (F.step p e.label) (spent + e.price) Y = none := by
      obtain ⟨e, he, witness⟩ := ih out
      exact ⟨e, List.mem_cons_of_mem _ he, witness⟩
    rw [scan] at hit
    split at hit
    · next gate =>
      cases call : child a.dst (F.step p a.label) (spent + a.price) T with
      | none => exact ⟨a, List.mem_cons_self, gate.1, gate.2, T, call⟩
      | some X => exact tail X (by simpa [call] using hit)
    · exact tail _ hit

theorem sound (back : Back A t b) (low : spent < k.cap)
    (hit : dfs k F A t b n s p spent T = none) :
    ∃ es, Walk A s t es ∧ spent + cost es < k.cap ∧
      F.finish p (labels es) = F.identity := by
  induction n generalizing s p spent T with
  | zero =>
    rw [dfs] at hit
    split at hit
    · next done =>
      obtain ⟨rfl, rfl⟩ := done
      exact ⟨[], .nil _, by simp [cost, low], rfl⟩
    · split at hit <;> contradiction
  | succ n ih =>
    rw [dfs] at hit
    split at hit
    · next done =>
      obtain ⟨rfl, rfl⟩ := done
      exact ⟨[], .nil _, by simp [cost, low], rfl⟩
    · split at hit
      · contradiction
      · obtain ⟨a, ha, rfl, gate, X, out⟩ := scan_hit hit
        have := back.nonneg a ha
        obtain ⟨as, w, small, id⟩ := ih (by omega) out
        exact ⟨a :: as, .cons ha w, by rw [cost]; omega, id⟩

theorem leaf_sound (back : Back A t b) (hit : leaf k F (s, t) A b = true) :
    ∃ es, Walk A s t es ∧ cost es < k.cap ∧ F.finish F.identity (labels es) = F.identity := by
  unfold leaf at hit
  dsimp only at hit
  cases out : dfs k F A t b 71 s F.identity 0 (fun _ _ => k.cap) with
  | none => simpa using sound back k.cap_pos out
  | some U => simp [out] at hit

end Negami.Search.Memo
