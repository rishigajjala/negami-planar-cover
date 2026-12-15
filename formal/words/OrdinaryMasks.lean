import Frames

/-!
The first five modes of Section 6.3. An invariant on the word read so
far specifies the current mask. It also gives the point at which the
two unmarked modes become full, including the fifth letter in rim mode.
-/

namespace Negami.Words

open List

variable {U V : Mask} {u v w : Word}

def support (U : Mask) : Word := alphabet.filter fun i => U.getLsbD i.val

def weight (U : Mask) : Nat := (support U).length

theorem mem_support (U : Mask) (i : Letter) :
    i ∈ support U ↔ U.getLsbD i.val = true := by
  rw [support, mem_filter]
  exact and_iff_right ((by decide : ∀ j : Letter, j ∈ alphabet) i)

theorem support_nodup (U : Mask) : (support U).Nodup := by
  apply Pairwise.filter
  exact (by decide : alphabet.Nodup)

theorem weight_bits (h : w.Nodup) : weight (bits w) = w.length := by
  have mem (i : Letter) := (mem_support (bits w) i).trans (bits_mem w _ i.isLt)
  exact Nat.le_antisymm
    ((support_nodup _).length_le_of_subset (fun ⦃i⦄ hi => (mem i).mp hi))
    (h.length_le_of_subset (fun ⦃i⦄ hi => (mem i).mpr hi))

theorem Frame.nodup (p : Frame) (h : w.Nodup) : (w.map p.f).Nodup := by
  apply Pairwise.map p.f _ (show w.Pairwise (· ≠ ·) from h)
  intro i j ne he
  have := congrArg p.g he
  rw [p.left, p.left] at this
  exact ne this

theorem Frame.weight_mask (p : Frame) (U : Mask) : weight (p.mask U) = weight U := by
  change weight (bits ((support U).map p.f)) = _
  rw [weight_bits (p.nodup (support_nodup U)), length_map]
  rfl

theorem Perfect.full_mask (h : Perfect w) : bits w = full := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_allOnes, decide_eq_true hi, bits_mem _ _ hi]
  exact h.covers _

namespace Ordinary

inductive Mode
  | bare
  | rim
  | one (h : Nat)
  deriving DecidableEq, Repr

def saturate (U : Mask) : Mask := if 4 ≤ weight U then full else U

def fresh (U : Mask) (w : Word) : Option Mask :=
  if U &&& bits w = 0 then some (U ||| bits w) else none

/-- Finite update on an angle, before transport to the next frame. -/
def update : Mode → Mask → Word → Option Mask
  | .bare, U, w => some (saturate (U ||| bits w))
  | .rim, U, w => if 4 ≤ weight U then some full else fresh U w
  | .one _, U, w => fresh U w

def state : Mode → Word → Mask
  | .bare, w => saturate (bits w)
  | .rim, w => if 4 < w.length then full else bits w
  | .one _, w => bits w

def Valid : Mode → Word → Prop
  | .bare, _ => True
  | .rim, w => (w.take 4).Nodup
  | .one _, w => w.Nodup

/-- The geometric input in the bare mode can be four positions
with distinct labels anywhere on the word. -/
def Four (w : Word) := ∃ t : Word, t.Nodup ∧ t.length = 4 ∧ t ⊆ w

theorem weight_or (U V : Mask) : weight U ≤ weight (U ||| V) := by
  apply (support_nodup U).length_le_of_subset
  intro i hi
  rw [mem_support, BitVec.getLsbD_or, Bool.or_eq_true]
  exact .inl ((mem_support U i).mp hi)

theorem saturate_add (U V : Mask) :
    saturate (saturate U ||| V) = saturate (U ||| V) := by
  by_cases h : 4 ≤ weight U
  · have large := Nat.le_trans h (weight_or U V)
    have su : saturate U = full := ite_eq_left h
    have fullLarge := Nat.le_trans (by decide : 4 ≤ weight full) (weight_or full V)
    rw [su, saturate, ite_eq_left fullLarge, saturate, ite_eq_left large]
  · have su : saturate U = U := ite_eq_right h
    rw [su]

variable {m : Mode}

theorem Valid.prefix (h : Valid m (u ++ v)) : Valid m u := by
  cases m with
  | bare => trivial
  | one => exact (nodup_append.mp h).1
  | rim =>
    change (take 4 (u ++ v)).Nodup at h
    rw [take_append] at h
    exact (nodup_append.mp h).1

theorem Valid.inFrame (h : Valid m w) (p : Frame) : Valid m (w.map p.f) := by
  cases m with
  | bare => trivial
  | one => exact p.nodup h
  | rim =>
    change ((w.map p.f).take 4).Nodup
    rw [← map_take]
    exact p.nodup h

theorem state_inFrame (p : Frame) (m : Mode) (w : Word) :
    p.mask (state m w) = state m (w.map p.f) := by
  cases m with
  | one => exact p.mask_bits w
  | bare =>
    simp only [state, saturate, ← p.mask_bits, p.weight_mask]
    split <;> simp
  | rim =>
    simp only [state, length_map]
    split <;> simp [p.mask_bits]

theorem state_empty (m : Mode) : state m [] = 0 := by
  cases m with
  | bare => decide
  | rim => decide
  | one => rfl

theorem fresh_append (h : (u ++ v).Nodup) :
    fresh (bits u) v = some (bits (u ++ v)) := by
  rw [fresh, ite_eq_left (bits_disjoint h), bits_append]

/-- This statement is used for non-link arcs. The only length
condition is that a rim angle emits exactly one letter. -/
theorem update_state (h : Valid m (u ++ v)) (size : m = .rim → v.length = 1) :
    update m (state m u) v = some (state m (u ++ v)) := by
  cases m with
  | bare =>
    rw [update, state, state, saturate_add, bits_append]
  | one => exact fresh_append h
  | rim =>
    have hv := size rfl
    by_cases hu : u.length < 4
    · have hlen : (u ++ v).length ≤ 4 := by rw [length_append]; omega
      have nd : (u ++ v).Nodup := by
        change ((u ++ v).take 4).Nodup at h
        rwa [take_of_length_le hlen] at h
      have small : ¬ 4 ≤ weight (bits u) := by
        rw [weight_bits (nodup_append.mp nd).1]
        omega
      rw [update, state, state, ite_eq_right (show ¬4 < u.length by omega),
        ite_eq_right (Nat.not_lt.mpr hlen), ite_eq_right small, fresh_append nd]
    · have big : 4 ≤ weight (state .rim u) := by
        rw [state]
        split
        · decide
        · next hle =>
          have nd := h.prefix
          change (u.take 4).Nodup at nd
          rw [take_of_length_le (by omega)] at nd
          rw [weight_bits nd]
          omega
      rw [update, ite_eq_left big, state, ite_eq_left (by rw [length_append]; omega)]

theorem Four.finish (h : Four w) : state .bare w = full := by
  obtain ⟨t, nd, size, sub⟩ := h
  have large : 4 ≤ weight (bits w) := by
    rw [← size]
    apply nd.length_le_of_subset
    intro i hi
    rw [mem_support, bits_mem _ _ i.isLt]
    exact sub hi
  rw [state, saturate, ite_eq_left large]

theorem rim_finish (size : 5 ≤ w.length) : state .rim w = full := by
  rw [state, ite_eq_left (show 4 < w.length by omega)]

theorem one_finish (h : Perfect w) (k : Nat) : state (.one k) w = full := h.full_mask

end Ordinary

end Negami.Words
