import Counts

/-!
A single family of inequalities suffices for the comparison. If every
available triple meets {x,y}, restoring a period contributes at least
one of x,y and exactly three letters in all. Balance at full length
then forces the inequality on the visible lists.
-/

namespace Negami.Words

open List

variable {cs : List Corner} {x y : Letter}

/-- N, the total number of marks visible to the finite search. -/
def visible (cs : List Corner) : Nat := (cs.flatMap Corner.fixed).length

/-- The total number of further copies actually inserted. -/
def periods : List Corner → Nat
  | [] => 0
  | c :: cs => c.extra + periods cs

/-- A pair must meet every *available* triple, including a bank where
the actual number of additional copies happens to be zero. -/
def Hits (cs : List Corner) (x y : Letter) : Prop :=
  ∀ c ∈ cs, 3 ≤ c.z → x ∈ c.triple ∨ y ∈ c.triple

def HitBound (cs : List Corner) : Prop :=
  ∀ x y : Letter, x ≠ y → Hits cs x y →
    3 * (baseCount cs x + baseCount cs y) ≤ visible cs

theorem six_counts (w : Word) :
    w.count 0 + w.count 1 + w.count 2 + w.count 3 + w.count 4 + w.count 5 =
      w.length := by
  have one : ∀ i : Letter,
      (if i == 0 then 1 else 0) + (if i == 1 then 1 else 0) +
      (if i == 2 then 1 else 0) + (if i == 3 then 1 else 0) +
      (if i == 4 then 1 else 0) + (if i == 5 then 1 else 0) = 1 := by decide
  induction w with
  | nil => rfl
  | cons i w ih =>
    have := one i
    simp only [length_cons, count_cons]
    omega

theorem length_copies (w : Word) (n : Nat) : (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, length_append, ih, Nat.succ_mul]

theorem CheckedList.restored_length (h : CheckedList cs) :
    (cs.flatMap Corner.actual).length = visible cs + 3 * periods cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have size : c.extra * c.triple.length = 3 * c.extra := by
      by_cases hn : c.extra = 0
      · simp [hn]
      rw [h.head.triple_length (h.head.allowed hn), Nat.mul_comm]
    have tail := ih h.tail
    unfold visible at tail ⊢
    rw [flatMap_cons, flatMap_cons, length_append, length_append, Corner.actual,
      length_append, length_copies, size, periods]
    omega

theorem Hits.periods_le (hit : Hits cs x y) (h : CheckedList cs) :
    periods cs ≤ added cs x + added cs y := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have tail := ih (fun d hd => hit d (mem_cons_of_mem _ hd)) h.tail
    have head : c.extra ≤ c.extra * c.triple.count x + c.extra * c.triple.count y := by
      by_cases hn : c.extra = 0
      · simp [hn]
      have pos (i : Letter) (hi : i ∈ c.triple) : c.extra ≤ c.extra * c.triple.count i :=
        Nat.le_mul_of_pos_right _ (count_pos_iff.mpr hi)
      rcases hit c mem_cons_self (h.head.allowed hn) with hx | hy
      · exact Nat.le_trans (pos x hx) (Nat.le_add_right _ _)
      · exact Nat.le_trans (pos y hy) (Nat.le_add_left _ _)
    rw [periods, added, added]
    omega

/-- At restored length the two counts sum to one third of all marks.
The actual extensions therefore imply every visible hitting-pair bound. -/
theorem Equation.hit_bound (eq : Equation cs) (h : CheckedList cs) : HitBound cs := by
  intro x y _ hit
  obtain ⟨q, hq⟩ := equation_iff.mp eq
  have fullLength := six_counts (cs.flatMap Corner.actual)
  rw [hq, hq, hq, hq, hq, hq, h.restored_length] at fullLength
  have hx := hq x
  have hy := hq y
  rw [count_actual] at hx hy
  have covered := hit.periods_le h
  omega

/-- An executable check using the six-bit masks of the last triples. -/
def hitsB (cs : List Corner) (x y : Letter) : Bool :=
  cs.all fun c => decide (3 ≤ c.z →
    (bits c.triple).getLsbD x.val = true ∨ (bits c.triple).getLsbD y.val = true)

theorem hitsB_iff (cs : List Corner) (x y : Letter) : hitsB cs x y = true ↔ Hits cs x y := by
  simp only [hitsB, all_eq_true, decide_eq_true_eq, bits_mem _ _ x.isLt,
    bits_mem _ _ y.isLt, Hits]

def pairTest (cs : List Corner) : Bool :=
  alphabet.all fun x => alphabet.all fun y =>
    decide (x ≠ y → hitsB cs x y = true →
      3 * (baseCount cs x + baseCount cs y) ≤ visible cs)

theorem pairTest_iff {cs : List Corner} : pairTest cs = true ↔ HitBound cs := by
  have all : ∀ i : Letter, i ∈ alphabet := by decide
  simp only [pairTest, all_eq_true, decide_eq_true_eq, hitsB_iff]
  exact ⟨fun h x y => h x (all x) y (all y), fun h x _ y _ => h x y⟩

/-- The partition alone implies the test. There is no noncrossing
assumption in this implication. -/
theorem stars_pairTest {α β : Type} [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}
    (stars : Stars group label marks) (h : CheckedList cs)
    (emits : cs.flatMap Corner.actual = marks.map label) : pairTest cs = true := by
  have eq := equation_iff.mpr (show Balanced (cs.flatMap Corner.actual) by
    rw [emits]; exact stars.balanced)
  exact pairTest_iff.mpr (eq.hit_bound h)

end Negami.Words
