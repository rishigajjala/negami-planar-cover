import Periods

/-!
Section 7.2. Work in one common frame. Each entry of a list of corners
has its own number of extra periods. Equal triples at different positions
are never identified. The six-bit witness rows use the same complement
and union operations as the comparison in the finite check.
-/

namespace Negami.Words

open List

variable {u v t : Word} {i j : Letter} {c : Corner} {cs : List Corner}

theorem Spaced.right (s : Spaced (u ++ v)) : Spaced v := by
  intro i hi j hj lt near
  rw [getElem_append_right' u hi, getElem_append_right' u hj]
  exact s _ _ _ _ (by omega) (by omega)

/-- Each repeated triple uses one label of each opposite pair. -/
def Transversal (t : Word) : Prop :=
  t.Nodup ∧ t.count 0 + t.count 1 = 1 ∧ t.count 2 + t.count 3 = 1 ∧
    t.count 4 + t.count 5 = 1

private theorem transversal_three (x y z : Letter)
    (hxy : axis x ≠ axis y) (hxz : axis x ≠ axis z) (hyz : axis y ≠ axis z) :
    Transversal [x, y, z] := by
  have all : ∀ a b d : Letter, axis a ≠ axis b → axis a ≠ axis d →
      axis b ≠ axis d → Transversal [a, b, d] := by
    unfold Transversal
    decide
  exact all x y z hxy hxz hyz

theorem Spaced.transversal (s : Spaced t) (ht : t.length = 3) : Transversal t := by
  match t with
  | x :: y :: z :: [] =>
    exact transversal_three x y z (s 0 (by simp) 1 (by simp) (by decide) (by decide))
      (s 0 (by simp) 2 (by simp) (by decide) (by decide))
      (s 1 (by simp) 2 (by simp) (by decide) (by decide))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at ht

theorem Corner.Checked.transversal (h : c.Checked) (hz : 3 ≤ c.z) :
    Transversal c.triple := by
  have hs := h.spacing
  rw [fixed, ite_eq_left hz] at hs
  exact hs.right.transversal (h.triple_length hz)

/-- All incidences have the local properties of Section 7.1. -/
def CheckedList (cs : List Corner) : Prop := ∀ c ∈ cs, c.Checked

theorem CheckedList.head (h : CheckedList (c :: cs)) : c.Checked := h c mem_cons_self
theorem CheckedList.tail (h : CheckedList (c :: cs)) : CheckedList cs :=
  fun d hd => h d (mem_cons_of_mem c hd)

/-- Counts on the finite lists. -/
def baseCount (cs : List Corner) (i : Letter) := (cs.flatMap Corner.fixed).count i

/-- The summation in (3), before using that the repeated words contain
each label at most once. A nonrepeatable word contributes zero. -/
def added : List Corner → Letter → Nat
  | [], _ => 0
  | c :: cs, i => c.extra * c.triple.count i + added cs i

theorem count_copies (t : Word) (n : Nat) (i : Letter) :
    (copies t n).count i = n * t.count i := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, count_append, ih, Nat.succ_mul]

theorem count_actual (cs : List Corner) (i : Letter) :
    (cs.flatMap Corner.actual).count i = baseCount cs i + added cs i := by
  induction cs with
  | nil => simp [baseCount, added]
  | cons c cs ih =>
    unfold baseCount at *
    rw [flatMap_cons, flatMap_cons, count_append, Corner.actual, count_append,
      count_copies, ih, count_append, added]
    omega

def Equation (cs : List Corner) : Prop :=
  ∃ q : Nat, ∀ i : Letter, baseCount cs i + added cs i = q

theorem equation_iff : Equation cs ↔ Balanced (cs.flatMap Corner.actual) := by
  simp only [Equation, Balanced, count_actual]

def EqualAxes (f : Letter → Nat) : Prop :=
  f 0 + f 1 = f 2 + f 3 ∧ f 0 + f 1 = f 4 + f 5

theorem CheckedList.added_axes (h : CheckedList cs) : EqualAxes (added cs) := by
  induction cs with
  | nil => simp [EqualAxes, added]
  | cons c cs ih =>
    have tail := ih h.tail
    by_cases hn : c.extra = 0
    · simpa [EqualAxes, added, hn] using tail
    obtain ⟨_, h₀, h₂, h₄⟩ := h.head.transversal (h.head.allowed hn)
    have pair (i j : Letter) (hp : c.triple.count i + c.triple.count j = 1) :
        c.extra * c.triple.count i + c.extra * c.triple.count j = c.extra := by
      rw [← Nat.mul_add, hp, Nat.mul_one]
    have := pair 0 1 h₀
    have := pair 2 3 h₂
    have := pair 4 5 h₄
    simp only [EqualAxes, added] at tail ⊢
    omega

theorem Equation.axis_test (eq : Equation cs) (h : CheckedList cs) :
    EqualAxes (baseCount cs) := by
  obtain ⟨q, hq⟩ := eq
  have := hq 0
  have := hq 1
  have := hq 2
  have := hq 3
  have := hq 4
  have := hq 5
  obtain ⟨h₂, h₄⟩ := h.added_axes
  unfold EqualAxes
  omega

/-- An available triple that can increase the count of i relative to j. -/
def CanGain (cs : List Corner) (i j : Letter) : Prop :=
  ∃ c ∈ cs, 3 ≤ c.z ∧ i ∈ c.triple ∧ j ∉ c.triple

theorem CheckedList.added_le (h : CheckedList cs) (no : ¬CanGain cs i j) :
    added cs i ≤ added cs j := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have rest : ¬CanGain cs i j := by
      rintro ⟨d, hd, hgain⟩
      exact no ⟨d, mem_cons_of_mem _ hd, hgain⟩
    refine Nat.add_le_add ?_ (ih h.tail rest)
    by_cases hn : c.extra = 0
    · simp [hn]
    have hz := h.head.allowed hn
    have hd := (h.head.transversal hz).1
    apply Nat.mul_le_mul_left
    by_cases hi : i ∈ c.triple
    · have hj : j ∈ c.triple := by
        refine Decidable.by_contra fun hnot => ?_
        exact no ⟨c, mem_cons_self, hz, hi, hnot⟩
      simp [nodup_iff_count_eq_ite.mp hd, hi, hj]
    · simp [count_eq_zero_of_not_mem hi]

/-- One six-bit row of `can_gain` in the comparison test. -/
def gains : List Corner → Letter → Mask
  | [], _ => 0
  | c :: cs, i =>
    if 3 ≤ c.z ∧ i ∈ c.triple then (full ^^^ bits c.triple) ||| gains cs i
    else gains cs i

theorem gains_iff (cs : List Corner) (i j : Letter) :
    (gains cs i).getLsbD j.val = true ↔ CanGain cs i j := by
  induction cs with
  | nil => simp [CanGain, gains]
  | cons c cs ih =>
    have split :
        CanGain (c :: cs) i j ↔
          (3 ≤ c.z ∧ i ∈ c.triple ∧ j ∉ c.triple) ∨ CanGain cs i j := by
      simp [CanGain]
    rw [split, gains]
    split
    · next test =>
      rw [BitVec.getLsbD_or, Bool.or_eq_true, BitVec.getLsbD_xor,
        BitVec.getLsbD_allOnes, decide_eq_true j.isLt, Bool.true_xor,
        Bool.not_eq_true', ← Bool.not_eq_true, bits_mem _ _ j.isLt, ih]
      simp [test.1, test.2]
    · next test =>
      rw [ih]
      exact ⟨Or.inr, fun h => h.resolve_left (fun h => test ⟨h.1, h.2.1⟩)⟩

theorem Equation.pair_test (eq : Equation cs) (h : CheckedList cs)
    (lt : baseCount cs i < baseCount cs j) : CanGain cs i j := by
  obtain ⟨q, hq⟩ := eq
  by_cases hg : (gains cs i).getLsbD j.val = true
  · exact (gains_iff cs i j).mp hg
  have no := mt (gains_iff cs i j).mpr hg
  have := hq i
  have := hq j
  have := h.added_le no
  omega

structure Passes (cs : List Corner) : Prop where
  axes : EqualAxes (baseCount cs)
  pairs : ∀ i j : Letter, baseCount cs i < baseCount cs j →
    (gains cs i).getLsbD j.val = true

theorem Equation.passes (eq : Equation cs) (h : CheckedList cs) : Passes cs :=
  ⟨eq.axis_test h, fun i j lt => (gains_iff cs i j).mpr (eq.pair_test h lt)⟩

/-- Neither noncrossing nor a bound on perimeter is needed for the tests. -/
theorem stars_comparison {α β : Type} [DecidableEq β] {marks : List α}
    {group : α → β} {label : α → Letter}
    (stars : Stars group label marks) (h : CheckedList cs)
    (emits : cs.flatMap Corner.actual = marks.map label) :
    Equation cs ∧ Passes cs := by
  have eq := equation_iff.mpr (show Balanced (cs.flatMap Corner.actual) by
    rw [emits]; exact stars.balanced)
  exact ⟨eq, eq.passes h⟩

end Negami.Words
