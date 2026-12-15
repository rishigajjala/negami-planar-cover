import Section7

/-!
Executable finite expansion of the local rules. The choices enumerate
the suffix starts, ordinary continuations, and disjoint prefix-suffix
pairs for closes. The inverse frame permutation is applied separately.
-/

namespace Negami.Words

open List

def allMasks : List Mask := (range 64).map (BitVec.ofNat 6)

theorem mem_allMasks (U : Mask) : U ∈ allMasks :=
  mem_map.mpr ⟨U.toNat, mem_range.mpr U.isLt, by simp⟩

def lengths (w : Word) : List Nat := range (min w.length 3 + 1)

theorem mem_lengths {h : Nat} {w : Word} : h ∈ lengths w ↔ h ≤ min w.length 3 := by
  rw [lengths, mem_range]; omega

def starts (w : Word) : List (Mask × Mask) :=
  (lengths w).map fun h => (0, bits (lastPart w h))

def continuations (w : Word) : List (Mask × Mask) :=
  (allMasks.filter fun U => decide
    (U ≠ 0 ∧ U ≠ full ∧ w.length ≤ 3 ∧ U &&& bits w = 0 ∧ U ||| bits w ≠ full)).map
    fun U => (U, U ||| bits w)

def closes (w : Word) : List (Mask × Mask) :=
  (lengths w).flatMap fun j =>
    ((lengths w).filter fun h => decide (1 ≤ j ∧ j + h ≤ w.length)).map fun h =>
      (full ^^^ bits (w.take j), bits (lastPart w h))

def choices (w : Word) : Nat → List (Mask × Mask)
  | 0 => starts w ++ continuations w
  | 1 => closes w
  | _ => []

variable {w : Word} {U V : Mask} {n : Nat}

theorem Step.mem_choices (s : Step U w V n) : (U, V) ∈ choices w n := by
  cases s with
  | start h bound =>
    exact mem_append_left _ (mem_map.mpr ⟨h, mem_lengths.mpr bound, rfl⟩)
  | @through w U ne proper short disj partialMask =>
    exact mem_append_right _ (mem_map.mpr ⟨U, mem_filter.mpr
      ⟨mem_allMasks U, decide_eq_true ⟨ne, proper, short, disj, partialMask⟩⟩, rfl⟩)
  | close j h pos pre suf fit =>
    exact mem_flatMap.mpr ⟨j, mem_lengths.mpr pre, mem_map.mpr
      ⟨h, mem_filter.mpr ⟨mem_lengths.mpr suf, decide_eq_true ⟨pos, fit⟩⟩, rfl⟩⟩

theorem mem_choices_iff : (U, V) ∈ choices w n ↔ Step U w V n := by
  refine ⟨?_, Step.mem_choices⟩
  intro h
  match n with
  | 0 =>
    rcases mem_append.mp h with start | through
    · obtain ⟨k, hk, he⟩ := mem_map.mp start
      cases he
      exact .start k (mem_lengths.mp hk)
    · obtain ⟨A, ha, he⟩ := mem_map.mp through
      cases he
      obtain ⟨ne, proper, short, disj, partialMask⟩ := of_decide_eq_true (mem_filter.mp ha).2
      exact .through ne proper short disj partialMask
  | 1 =>
    obtain ⟨j, hj, hh⟩ := mem_flatMap.mp h
    obtain ⟨k, hk, he⟩ := mem_map.mp hh
    cases he
    obtain ⟨suf, fit⟩ := mem_filter.mp hk
    obtain ⟨pos, size⟩ := of_decide_eq_true fit
    exact .close j k pos (mem_lengths.mp hj) (mem_lengths.mp suf) size
  | _ + 2 => simp [choices] at h

end Negami.Words
