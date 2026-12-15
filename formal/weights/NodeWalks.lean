import Tables

/-!
The maximum-weight calculation at a node. Unreachable entries are
represented by none. We prove exactness for walks in the table rows.
Only the upper bound is needed for the actual choices at a node.
-/

namespace Negami.Weights

open List

abbrev Scores := Nat → Option Int

def Reaches (c : Int) (s : Option Int) : Prop := ∃ a, s = some a ∧ c ≤ a

def best : Option Int → Option Int → Option Int
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, b => b

theorem best_iff (s t : Option Int) (c : Int) :
    Reaches c (best s t) ↔ Reaches c s ∨ Reaches c t := by
  cases s <;> cases t <;> simp [best, Reaches] <;> omega

theorem plus_iff (s : Option Int) (c w : Int) :
    Reaches c (s.map (· + w)) ↔ Reaches (c - w) s := by
  cases s <;> simp [Reaches] <;> omega

def start (x : Nat) : Scores := fun y => if x = y then some 0 else none

theorem start_iff (x y : Nat) (c : Int) :
    Reaches c (start x y) ↔ x = y ∧ c ≤ 0 := by
  by_cases h : x = y <;> simp [Reaches, start, h]

def within (bound : Int) : Option Int → Bool
  | some a => decide (a ≤ bound)
  | none => true

theorem within_iff (bound : Int) (s : Option Int) :
    within bound s = true ↔ ∀ c, Reaches c s → c ≤ bound := by
  cases s with
  | none => simp [within, Reaches]
  | some a =>
    simp [within, Reaches]
    exact ⟨fun h _ hc => Int.le_trans hc h, fun h => h a (Int.le_refl a)⟩

namespace Table

variable (B : Table) (T : Catalog) (z : Nat)

/-- A single step charges the angle and the allowance of the arrival color. -/
def charge (i x y : Nat) : Int :=
  (B.alpha x y (T.localZ i z) : Int) + B.allowance y

inductive Passage (B : Table) (T : Catalog) (z : Nat) :
    Nat → Nat → Nat → Nat → Int → Prop
  | nil (i x : Nat) : Passage B T z i x 0 x 0
  | cons {i x y n q : Nat} {c : Int} (edge : (x, y) ∈ B.row T i)
      (tail : Passage B T z (T.next i) y n q c) :
      Passage B T z i x (n+1) q (B.charge T z i x y + c)

def relax (i : Nat) (d : Scores) (y : Nat) : List (Nat × Nat) → Option Int
  | [] => none
  | (x, w) :: tail =>
      if w = y then best ((d x).map (· + B.charge T z i x y)) (relax i d y tail)
      else relax i d y tail

theorem relax_iff (i : Nat) (d : Scores) (y : Nat) (row : List (Nat × Nat)) (c : Int) :
    Reaches c (B.relax T z i d y row) ↔
      ∃ x, (x, y) ∈ row ∧ Reaches (c - B.charge T z i x y) (d x) := by
  induction row with
  | nil => simp [relax, Reaches]
  | cons e row ih =>
    obtain ⟨a, w⟩ := e
    by_cases h : w = y
    · subst w
      rw [relax, ite_eq_left rfl, best_iff, plus_iff, ih]
      constructor
      · rintro (first | ⟨x, hx, cost⟩)
        · exact ⟨a, mem_cons_self, first⟩
        · exact ⟨x, mem_cons_of_mem _ hx, cost⟩
      · rintro ⟨x, hx, cost⟩
        rcases mem_cons.mp hx with eq | tail
        · cases eq
          exact Or.inl cost
        · exact Or.inr ⟨_, tail, cost⟩
    · rw [relax, ite_eq_right h, ih]
      simp [Ne.symm h]

def advance : Nat → Nat → Scores → Scores
  | 0, _, d => d
  | n+1, i, d =>
    advance n (T.next i) (fun y => B.relax T z i d y (B.row T i))

/-- Exactness for arbitrary initial scores. The strip parameter stays
fixed even though the root type changes at each step. -/
theorem advance_iff (n i : Nat) (d : Scores) (q : Nat) (c : Int) :
    Reaches c (B.advance T z n i d q) ↔
      ∃ x a, B.Passage T z i x n q a ∧ Reaches (c - a) (d x) := by
  induction n generalizing i d with
  | zero =>
    rw [advance]
    constructor
    · exact fun h => ⟨q, 0, .nil _ _, by simpa using h⟩
    · rintro ⟨x, a, path, h⟩
      cases path
      simpa using h
  | succ n ih =>
    rw [advance, ih]
    constructor
    · rintro ⟨y, a, path, h⟩
      obtain ⟨x, edge, cost⟩ := (B.relax_iff T z i d y _ _).mp h
      exact ⟨x, _, .cons edge path, by
        rw [show c - (B.charge T z i x y + a) = c - a - B.charge T z i x y by omega]
        exact cost⟩
    · rintro ⟨x, a, path, h⟩
      cases path with
      | @cons _ _ y _ _ b edge tail =>
        refine ⟨y, b, tail, (B.relax_iff T z i d y _ _).mpr ⟨x, edge, ?_⟩⟩
        rw [show c - b - B.charge T z i x y = c - (B.charge T z i x y + b) by omega]
        exact h

def returns (i x : Nat) : Bool :=
  within (limit (T.degree i)) (B.advance T z (T.degree i) i (start x) x)

theorem returns_iff (i x : Nat) :
    B.returns T z i x = true ↔
      ∀ c, B.Passage T z i x (T.degree i) x c → c ≤ limit (T.degree i) := by
  rw [returns, within_iff]
  constructor
  · intro h c path
    apply h
    rw [advance_iff]
    exact ⟨x, c, path, (start_iff ..).mpr ⟨rfl, by omega⟩⟩
  · intro h c reached
    obtain ⟨y, a, path, cost⟩ := (B.advance_iff T z _ _ _ _ _).mp reached
    obtain ⟨rfl, le⟩ := (start_iff ..).mp cost
    exact Int.le_trans (by omega) (h _ path)

end Table

end Negami.Weights
