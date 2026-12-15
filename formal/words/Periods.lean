import Masks

/-!
The certificate supplies a finite marked word for each incidence. At a
repeatable bank the finite word already includes one extra copy of its
last three letters. We prove that any further copies preserve exactly
the same prefix and suffix rules, including the disjointness condition.
-/

namespace Negami.Words

open List

def axis (i : Letter) : Nat := i.val / 2

/-- The two per-position checks performed on the finite marked word. -/
def Periodic (w : Word) : Prop :=
  ∀ i (hi : i < w.length) j (hj : j < w.length), i + 3 = j → w[i] = w[j]

def Spaced (w : Word) : Prop :=
  ∀ i (hi : i < w.length) j (hj : j < w.length),
    i < j → j < i + 3 → axis w[i] ≠ axis w[j]

variable {u v w t : Word} {i j n : Nat} {U V : Mask}

theorem Periodic.sparse (p : Periodic w) : Sparse w := by
  have pos : ∀ i (hi : i < w.length), w[i] ∈ w.take 3 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases ht : i < 3
      · exact mem_iff_getElem.mpr ⟨i, by rw [length_take]; omega, by simp⟩
      · have hs : i - 3 < i := by omega
        rw [← p (i - 3) (by omega) i hi (by omega)]
        exact ih (i - 3) hs (by omega)
  refine ⟨w.take 3, by rw [length_take]; omega, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_iff_getElem.mp hx
  exact pos i hi

/-- Append copies in the same order as the triple of marks at the end. -/
def copies (t : Word) : Nat → Word
  | 0 => []
  | n + 1 => copies t n ++ t

theorem copies_left (w : Word) (n : Nat) : copies w (n + 1) = w ++ copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change copies w (n + 1) ++ w = w ++ (copies w n ++ w)
    rw [ih, append_assoc]

theorem copies_subset (t : Word) (n : Nat) : copies t n ⊆ t := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    intro x hx
    exact (mem_append.mp hx).elim (fun h => ih h) id

theorem lastPart_append_le (u v : Word) (hj : j ≤ v.length) :
    lastPart (u ++ v) j = lastPart v j := by
  unfold lastPart
  rw [length_append, show u.length + v.length - j = u.length + (v.length - j) by omega,
    drop_length_add_append]

/-- A corner in a chosen common frame, or an empty word on a link.
`marks` is the table entry before the optional extra triple is included.
`extra` counts periods *beyond* the one included for z ≥ 3. -/
structure Corner where
  marks : Word
  z : Nat
  extra : Nat

namespace Corner

def triple (c : Corner) : Word := lastPart c.marks 3

def fixed (c : Corner) : Word :=
  if 3 ≤ c.z then c.marks ++ c.triple else c.marks

def actual (c : Corner) : Word := c.fixed ++ copies c.triple c.extra

/-- Only the finite checks and the meaning of the extension flag are
needed. In particular there is no bound on the number of further copies. -/
structure Checked (c : Corner) : Prop where
  bank : 3 ≤ c.z → 3 ≤ c.marks.length
  allowed : c.extra ≠ 0 → 3 ≤ c.z
  period : Periodic c.fixed
  spacing : Spaced c.fixed

variable {c : Corner}

theorem Checked.triple_length (h : c.Checked) (hz : 3 ≤ c.z) : c.triple.length = 3 := by
  have hm := h.bank hz
  rw [triple, lastPart, length_drop]
  omega

theorem Checked.six (h : c.Checked) (hz : 3 ≤ c.z) : 6 ≤ c.fixed.length := by
  have hm := h.bank hz
  rw [fixed, ite_eq_left hz, length_append, h.triple_length hz]
  omega

theorem Checked.sparse (h : c.Checked) : Sparse c.actual := by
  apply h.period.sparse.sub
  intro x hx
  rcases mem_append.mp hx with hv | ht
  · exact hv
  have hn : c.extra ≠ 0 := by
    intro hn
    simp [hn, copies] at ht
  rw [fixed, ite_eq_left (h.allowed hn)]
  exact mem_append_right _ (copies_subset c.triple c.extra ht)

end Corner

/-- If two words have length at least six and agree at both ends up to
length three, the same choices of disjoint prefix and suffix fit in each. -/
structure SameEnds (u v : Word) : Prop where
  lengths : u = v ∨ (6 ≤ u.length ∧ 6 ≤ v.length)
  pre : ∀ j, j ≤ 3 → u.take j = v.take j
  suf : ∀ j, j ≤ 3 → lastPart u j = lastPart v j

theorem SameEnds.symm (h : SameEnds u v) : SameEnds v u :=
  ⟨h.lengths.imp Eq.symm And.symm, fun j hj => (h.pre j hj).symm,
    fun j hj => (h.suf j hj).symm⟩

theorem SameEnds.transfer (e : SameEnds u v) (s : Step U u V n) : Step U v V n := by
  rcases e.lengths with rfl | ⟨hu, hv⟩
  · exact s
  cases s with
  | start j hj =>
    rw [e.suf j (by omega)]
    exact .start j (by omega)
  | through _ _ short => omega
  | close j k pos hj hk fit =>
    rw [e.pre j (by omega), e.suf k (by omega)]
    exact .close j k pos (by omega) (by omega) (by omega)

variable {c : Corner}

theorem Corner.Checked.ends (h : c.Checked) : SameEnds c.actual c.fixed := by
  by_cases hn : c.extra = 0
  · have he : c.actual = c.fixed := by simp [actual, hn, copies]
    exact ⟨.inl he, by simp [he], by simp [he]⟩
  have hz := h.allowed hn
  have hf := h.six hz
  refine ⟨.inr ⟨by rw [actual, length_append]; omega, hf⟩, ?_, ?_⟩
  · intro j hj
    exact take_append_of_le_length (by omega)
  · intro j hj
    have ht : j ≤ c.triple.length := by rw [h.triple_length hz]; exact hj
    have hs : lastPart c.fixed j = lastPart c.triple j := by
      rw [fixed, ite_eq_left hz, lastPart_append_le _ _ ht]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hs, actual, hk, copies, ← append_assoc, lastPart_append_le _ _ ht]

theorem Corner.Checked.step_iff (h : c.Checked) :
    Step U c.actual V n ↔ Step U c.fixed V n :=
  ⟨h.ends.transfer, h.ends.symm.transfer⟩

/-- A run on the arbitrarily long list supplies a step on the fixed list. -/
theorem Read.fixed (r : Read u c.actual v n) (hu : Good u) (h : c.Checked) :
    Step (bits u) c.fixed (bits v) n :=
  h.step_iff.mp (r.corner hu h.sparse)

end Negami.Words
