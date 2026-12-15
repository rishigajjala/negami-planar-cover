import Read

/-! Six-bit masks and the three corner rules of Section 7.1. -/

namespace Negami.Words

open List

abbrev Mask := BitVec 6
abbrev full : Mask := BitVec.allOnes 6

/-- Bit number i is set when label i occurs. -/
def bits : Word → Mask
  | [] => 0
  | x :: xs => (1#6 <<< x.val) ||| bits xs

variable {u v w a b : Word} {n : Nat}

theorem bits_mem (w : Word) (i : Nat) (hi : i < 6) :
    (bits w).getLsbD i = true ↔ (⟨i, hi⟩ : Letter) ∈ w := by
  induction w with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [bits, BitVec.getLsbD_or, Bool.or_eq_true, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_one, ih, mem_cons, Fin.ext_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    apply or_congr_left
    omega

theorem bits_append (u w : Word) : bits (u ++ w) = bits u ||| bits w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Bool.eq_iff_iff, BitVec.getLsbD_or, Bool.or_eq_true, bits_mem _ i hi,
      bits_mem _ i hi, bits_mem _ i hi, mem_append]

theorem bits_nonzero (h : u ≠ []) : bits u ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_nil u h
  have hx' := (bits_mem u x.val x.isLt).mpr hx
  intro he
  simp [he] at hx'

theorem Good.proper (h : Good u) : bits u ≠ full := by
  obtain ⟨x, hx⟩ := h.missing
  intro he
  exact hx ((bits_mem u x.val x.isLt).mp (by rw [he, BitVec.getLsbD_allOnes]; exact decide_eq_true x.isLt))

theorem bits_disjoint (h : (u ++ w).Nodup) : bits u &&& bits w = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Bool.eq_iff_iff, BitVec.getLsbD_and, Bool.and_eq_true, bits_mem _ i hi,
      bits_mem _ i hi]
  change _ ↔ (0#6).getLsbD i = true
  rw [BitVec.getLsbD_zero]
  exact ⟨fun ⟨h₁, h₂⟩ => False.elim ((nodup_append.mp h).2.2 _ h₁ _ h₂ rfl),
    fun h => by contradiction⟩

theorem Perfect.complement (h : Perfect (u ++ w)) :
    bits u = full ^^^ bits w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm := mem_append.mp (h.covers ⟨i, hi⟩)
  have hd := (nodup_append.mp h.nodup).2.2
  rw [Bool.eq_iff_iff, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes]
  rw [decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, bits_mem _ i hi,
    bits_mem _ i hi]
  exact ⟨fun h₁ h₂ => hd _ h₁ _ h₂ rfl, fun h₂ => hm.resolve_right h₂⟩

/-- Last j letters, with j=0 giving the empty list. -/
def lastPart (w : Word) (j : Nat) := w.drop (w.length - j)

theorem lastPart_append (a b : Word) : lastPart (a ++ b) b.length = b := by
  simp [lastPart]

/-- The corner transitions before inverse frame transport. The last
parameter is 0 for ordinary steps and 1 for a close. -/
inductive Step : Mask → Word → Mask → Nat → Prop
  | start {w : Word} (h : Nat) (bound : h ≤ min w.length 3) :
      Step 0 w (bits (lastPart w h)) 0
  | through {w : Word} {U : Mask} (nonempty : U ≠ 0) (proper : U ≠ full)
      (short : w.length ≤ 3) (fresh : U &&& bits w = 0) (partialMask : U ||| bits w ≠ full) :
      Step U w (U ||| bits w) 0
  | close {w : Word} (j h : Nat) (positive : 1 ≤ j) (pre : j ≤ min w.length 3)
      (suf : h ≤ min w.length 3) (fit : j + h ≤ w.length) :
      Step (full ^^^ bits (w.take j)) w (bits (lastPart w h)) 1

theorem Step.at_most_one {U V : Mask} (h : Step U w V n) : n ≤ 1 := by
  cases h <;> decide

/-- An empty step preserves the mask and has no close. -/
theorem Step.empty {U V : Mask} (s : Step U [] V n) : n = 0 ∧ V = U := by
  cases s with
  | start j hj =>
    have he : j = 0 := by simpa using hj
    subst j
    exact ⟨rfl, rfl⟩
  | through => simp [bits]
  | close j k pos pre =>
    simp at pre
    omega

/-- Compression of an arbitrary letter run at a corner. In particular,
a run that starts nonempty can close and start another interval on the
same corner. The prefix and suffix are disjoint in the word. -/
theorem Read.corner (run : Read u w v n) (hu : Good u) (s : Sparse w) :
    Step (bits u) w (bits v) n := by
  have hv := run.good hu
  cases n with
  | zero =>
    by_cases he : u = []
    · subst u
      obtain ⟨p, rfl⟩ := run.suffix
      have hlen := (s.sub (subset_append_right p v)).short hv.nodup
      have hb : v.length ≤ min (p ++ v).length 3 := by
        simp only [length_append, Nat.le_min]
        omega
      simpa only [bits, lastPart_append] using Step.start v.length hb
    · have he' := run.extend he
      subst v
      have hw := s.short (nodup_append.mp hv.nodup).2.1
      rw [bits_append]
      exact .through (bits_nonzero he) hu.proper hw (bits_disjoint hv.nodup)
        (by rw [← bits_append]; exact hv.proper)
  | succ n =>
    have hne : u ≠ [] := by
      intro h
      subst u
      have := run.from_empty s
      omega
    obtain ⟨a, x, b, m, rfl, left, done, right⟩ := run.firstClose
    have hs := s.sub (subset_append_right (a ++ [x]) b)
    have hn := right.from_empty hs
    subst n
    have he := left.extend hne
    subst m
    rw [append_assoc] at done
    obtain ⟨p, rfl⟩ := right.suffix
    have hj := (s.sub (subset_append_left (a ++ [x]) (p ++ v))).short
      (nodup_append.mp done.nodup).2.1
    have hh := (hs.sub (subset_append_right p v)).short hv.nodup
    have pre : ((a ++ [x]) ++ (p ++ v)).take (a ++ [x]).length = a ++ [x] := by
      rw [take_append_of_le_length (Nat.le_refl _), take_length]
    have suf : lastPart ((a ++ [x]) ++ (p ++ v)) v.length = v := by
      rw [← append_assoc (a ++ [x]) p v, lastPart_append]
    have st : Step (full ^^^ bits (((a ++ [x]) ++ (p ++ v)).take (a ++ [x]).length))
        ((a ++ [x]) ++ (p ++ v)) (bits (lastPart ((a ++ [x]) ++ (p ++ v)) v.length)) 1 := by
      apply Step.close <;> simp only [Nat.le_min, length_append, length_cons, length_nil] at * <;> omega
    rw [pre, suf, ← done.complement] at st
    exact st

end Negami.Words
