import ExactSteps

/-!
Section 4.2 at the word level. The strip labels follow 024135.
A bank reads one parity in either direction, with all its interior
indices and either choice at each endpoint. The proofs derive the
extra-triple description for every length m ≥ 8.
-/

namespace Negami.Words.Strip

open List

/-- The formula has successive values 0, 2, 4, 1, 3, 5 and repeats. -/
def lab (i : Nat) : Letter := ⟨2 * (i % 3) + (i % 6) / 3, by omega⟩

theorem first_six : (range 6).map lab = [0, 2, 4, 1, 3, 5] := by decide

theorem period_six (i : Nat) : lab (i + 6) = lab i := by
  apply Fin.ext
  simp only [lab]
  omega

theorem axis_lab (i : Nat) : axis (lab i) = i % 3 := by
  change (2 * (i % 3) + (i % 6) / 3) / 2 = i % 3
  omega

theorem periodic_index (i t : Nat) : lab (i + 6*t) = lab i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show i + 6*(t+1) = i + 6*t + 6 by omega, period_six, ih]

/-- Increasing the strip length by two acts on the right end by a
permutation preserving the three opposite pairs. Three such changes
restore the original frame. -/
def shift : Frame :=
  let atIndex := fun x : Letter => axis x + 3*(x.val % 2)
  ⟨fun x => lab (atIndex x + 2), fun x => lab (atIndex x + 4),
    by decide, by decide, by decide⟩

theorem shift_lab (i : Nat) : shift.f (lab i) = lab (i+2) := by
  have h : ∀ j : Fin 6, shift.f (lab j.val) = lab (j.val+2) := by decide
  have he : lab (i%6) = lab i := by
    apply Fin.ext
    simp only [lab]
    omega
  have he₂ : lab (i%6 + 2) = lab (i+2) := by
    apply Fin.ext
    simp only [lab]
    omega
  have r := h ⟨i%6, by omega⟩
  change shift.f (lab (i%6)) = lab (i%6 + 2) at r
  rwa [he, he₂] at r

theorem shift_three : shift.mul (shift.mul shift) = Frame.one := Frame.ext (by decide)

/-- The two directions enumerate the same indices in reverse order. -/
def slot (rev : Bool) (n i : Nat) := if rev then n - 1 - i else i

def bank (rev : Bool) (a n : Nat) : Word :=
  (range n).map fun i => lab (a + 2 * slot rev n i)

variable {rev : Bool} {a n i : Nat}

@[simp] theorem bank_length (rev : Bool) (a n : Nat) : (bank rev a n).length = n := by
  simp [bank]

theorem at_bank (h : i < (bank rev a n).length) :
    (bank rev a n)[i] = lab (a + 2 * slot rev n i) := by simp [bank]

theorem reverse_bank (a n : Nat) : bank true a n = (bank false a n).reverse := by
  apply ext_getElem (by simp)
  intro i hi hj
  rw [at_bank, getElem_reverse, at_bank]
  simp [slot]

theorem periodic (rev : Bool) (a n : Nat) : Periodic (bank rev a n) := by
  intro i hi j hj eq
  rw [at_bank, at_bank]
  rw [bank_length] at hi hj
  cases rev with
  | false =>
    simp only [slot, Bool.false_eq_true, ↓reduceIte]
    rw [show a + 2*j = a + 2*i + 6 by omega, period_six]
  | true =>
    simp only [slot, ↓reduceIte]
    rw [show a + 2*(n-1-i) = a + 2*(n-1-j) + 6 by omega, period_six]

theorem spaced (rev : Bool) (a n : Nat) : Spaced (bank rev a n) := by
  intro i hi j hj lt near
  rw [at_bank, at_bank, axis_lab, axis_lab]
  rw [bank_length] at hi hj
  cases rev <;> simp only [slot, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Adding three sites preserves the initial sequence, including
when the reading starts at the right end of the strip. -/
theorem prefix_bank (rev : Bool) (a n : Nat) :
    (bank rev a (n + 3)).take n = bank rev a n := by
  apply ext_getElem (by rw [length_take, bank_length, bank_length]; omega)
  intro i hi hj
  rw [getElem_take, at_bank, at_bank]
  rw [bank_length] at hj
  cases rev with
  | false => rfl
  | true =>
    simp only [slot, ↓reduceIte]
    rw [show a + 2*(n+3-1-i) = a + 2*(n-1-i) + 6 by omega, period_six]

private theorem period_end {w : Word} (h : Periodic w) (hn : 3 ≤ n)
    (size : w.length = n + 3) :
    w = w.take n ++ lastPart (w.take n) 3 := by
  have hlen : (w.take n).length = n := by rw [length_take, size]; omega
  have eq : w.drop n = lastPart (w.take n) 3 := by
    unfold lastPart
    rw [hlen]
    apply ext_getElem (by rw [length_drop, size, length_drop, hlen]; omega)
    intro i hi hj
    rw [getElem_drop, getElem_drop, getElem_take]
    exact (h _ _ _ _ (by omega)).symm
  rw [← eq, take_append_drop]

theorem bank_step (rev : Bool) (a : Nat) (hn : 3 ≤ n) :
    bank rev a (n + 3) = bank rev a n ++ lastPart (bank rev a n) 3 := by
  have h := period_end (periodic rev a (n + 3)) hn (bank_length ..)
  rw [prefix_bank] at h
  exact h

theorem bank_steps (rev : Bool) (a t : Nat) (hn : 3 ≤ n) :
    bank rev a (n + 3*t) = bank rev a n ++ copies (lastPart (bank rev a n) 3) t ∧
    lastPart (bank rev a (n + 3*t)) 3 = lastPart (bank rev a n) 3 := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
    have ht : 3 ≤ n + 3*t := by omega
    have len : (lastPart (bank rev a n) 3).length = 3 := by
      rw [lastPart, length_drop, bank_length]
      omega
    rw [show n + 3*(t + 1) = n + 3*t + 3 by omega, bank_step rev a ht, ih.2, ih.1]
    constructor
    · rw [copies, append_assoc]
    · have last := lastPart_append (bank rev a n ++ copies (lastPart (bank rev a n) 3) t)
        (lastPart (bank rev a n) 3)
      rwa [len] at last

/-- Both banks use the same b, r, t. -/
def Phase (m b r t : Nat) : Prop :=
  (b = 8 ∨ b = 9) ∧ r < 3 ∧ m = b + 2*r + 6*t

theorem phase_exists {m : Nat} (hm : 8 ≤ m) : ∃ b r t, Phase m b r t := by
  refine ⟨8 + ((m - 8) % 6) % 2, ((m - 8) % 6) / 2, (m - 8) / 6, ?_⟩
  unfold Phase
  omega

theorem phase_unique {m b r t b' r' t' : Nat} (p : Phase m b r t)
    (q : Phase m b' r' t') : b = b' ∧ r = r' ∧ t = t' := by
  unfold Phase at *
  omega

def parameter (r t : Nat) := if t = 0 then r else r + 3

theorem parameter_info {r t : Nat} (hr : r < 3) :
    parameter r t < 6 ∧ parameter r t % 3 = r ∧
    (3 ≤ parameter r t ↔ 0 < t) := by
  unfold parameter
  split <;> omega

/-- Which parity to read, which endpoints are marked, and which way
to read. The low and high flags are relative to increasing indices. -/
structure Flags where
  parity : Fin 2
  low : Bool
  high : Bool
  rev : Bool

namespace Flags

/-- The same-parity interior consists of p+2, p+4, ... strictly below m. -/
def interior (f : Flags) (m : Nat) := (m - 1 - f.parity.val) / 2

def width (f : Flags) (m : Nat) := f.interior m + f.low.toNat + f.high.toNat

def start (f : Flags) := f.parity.val + (if f.low then 0 else 2)

def marks (f : Flags) (m : Nat) := bank f.rev f.start (f.width m)

theorem interior_iff (f : Flags) {m i : Nat} (hm : 8 ≤ m) :
    i < f.interior m ↔ f.parity.val + 2*(i+1) < m := by
  unfold interior
  omega

theorem high_index (f : Flags) {m : Nat} (hm : 8 ≤ m) :
    let high := f.parity.val + 2*(f.interior m + 1)
    m ≤ high ∧ high ≤ m + 1 := by
  simp only [interior]
  omega

theorem width_ge (f : Flags) {m : Nat} (hm : 8 ≤ m) : 3 ≤ f.width m := by
  unfold width interior
  omega

theorem width_add (f : Flags) {m : Nat} (hm : 8 ≤ m) (t : Nat) :
    f.width (m + 6*t) = f.width m + 3*t := by
  unfold width interior
  omega

/-- Exactly the marked positions of this parity in the tour 0 through
m+1. The only choices are the two ports outside the interior 2 through m−1. -/
def selected (f : Flags) (m x : Nat) : Prop :=
  x ≤ m + 1 ∧ x % 2 = f.parity.val ∧
    (x < 2 → f.low = true) ∧ (m ≤ x → f.high = true)

theorem selected_iff (f : Flags) {m x : Nat} (hm : 8 ≤ m) :
    f.selected m x ↔ ∃ i, i < f.width m ∧ x = f.start + 2*i := by
  constructor
  · intro sel
    refine ⟨(x - f.start) / 2, ?_⟩
    cases f with
    | mk p lo hi rev =>
      cases lo <;> cases hi <;>
        simp [selected, width, interior, start] at sel ⊢ <;> omega
  · rintro ⟨i, bound, rfl⟩
    cases f with
    | mk p lo hi rev =>
      cases lo <;> cases hi <;>
        simp [selected, width, interior, start] at bound ⊢ <;> omega

theorem mem_marks (f : Flags) {m : Nat} (hm : 8 ≤ m) (x : Letter) :
    x ∈ f.marks m ↔ ∃ i, f.selected m i ∧ lab i = x := by
  have asc : x ∈ bank false f.start (f.width m) ↔
      ∃ i, f.selected m i ∧ lab i = x := by
    rw [bank, mem_map]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨_, (f.selected_iff hm).mpr ⟨i, mem_range.mp hi, rfl⟩, h⟩
    · rintro ⟨i, sel, h⟩
      obtain ⟨j, hj, rfl⟩ := (f.selected_iff hm).mp sel
      exact ⟨j, mem_range.mpr hj, h⟩
  unfold marks
  cases f.rev with
  | false => exact asc
  | true => rwa [reverse_bank, mem_reverse]

def template (f : Flags) (b r t : Nat) : Corner :=
  ⟨f.marks (b + 2*r), parameter r t, t - 1⟩

variable {m b r t : Nat}

theorem fixed (f : Flags) (p : Phase m b r t) :
    (f.template b r t).fixed =
      bank f.rev f.start (f.width (b + 2*r) + if t = 0 then 0 else 3) := by
  obtain ⟨hb, hr, _⟩ := p
  have hn := f.width_ge (m := b + 2*r) (by omega)
  by_cases ht : t = 0
  · simp [Corner.fixed, template, parameter, ht, marks, Nat.not_le.mpr hr]
  · simp only [Corner.fixed, template, parameter, ht, ↓reduceIte]
    rw [ite_eq_left (by omega), bank_step _ _ hn]
    rfl

theorem checked (f : Flags) (p : Phase m b r t) : (f.template b r t).Checked := by
  have hn := f.width_ge (m := b + 2*r) (by obtain ⟨hb, _, _⟩ := p; omega)
  constructor
  · intro _
    simpa [template, marks] using hn
  · simp only [template, parameter]
    split <;> omega
  · rw [f.fixed p]
    exact periodic _ _ _
  · rw [f.fixed p]
    exact spaced _ _ _

theorem emitted (f : Flags) (p : Phase m b r t) :
    (f.template b r t).actual = f.marks m := by
  have hm : 8 ≤ b + 2*r := by obtain ⟨hb, _, _⟩ := p; omega
  have hn := f.width_ge hm
  rw [Corner.actual, f.fixed p, marks, p.2.2, f.width_add hm, (bank_steps _ _ t hn).1]
  cases t with
  | zero => simp [copies, template]
  | succ t =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [bank_step _ _ hn, append_assoc]
    rw [copies_left]
    rfl

/-- The enumerated choices for the finite strip template are exactly
the realizable letter runs on the whole marked bank in either direction. -/
theorem exact_choices (f : Flags) (p : Phase m b r t)
    {u : Word} {V : Mask} {n : Nat} (hu : Good u) :
    (bits u, V) ∈ choices (f.template b r t).fixed n ↔
      ∃ v, Read u (f.marks m) v n ∧ bits v = V := by
  rw [choices_iff_read (f.checked p) hu, f.emitted p]

end Flags

end Negami.Words.Strip
