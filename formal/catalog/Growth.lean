import PhysicalFrames

/-!
A bank is a gap of marked letters, with zero or one additional marked
letter at each end. One increase in the length of the strip by six has
two descriptions. It appends a triple to each geometric gap, and appends
a possibly rotated triple to the marks of each recorded corner. The
monoid lemma below extends agreement at zero and one increase to every
number of increases.
-/
namespace Negami.Physical

open Words List

theorem copies_nil (k : Nat) : copies [] k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies, ih]; rfl

theorem marked_append (a b : Trace) : marked (a ++ b) = marked a ++ marked b := by
  simp [marked]

@[simp] theorem marked_dots (w : Word) : marked (dots w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => change x :: marked (dots xs) = _; rw [ih]

def Item.trim (a : Item) : Item := { a with gap := [] }

def Item.period (a : Item) : Word := lastPart (marked a.gap) 3

def grow (k : Nat) (a : Item) : Item :=
  { a with gap := a.gap ++ dots (copies a.period k) }

@[simp] theorem grow_zero (a : Item) : grow 0 a = a := by
  simp [grow, copies, dots]

@[simp] theorem grow_trim (a : Item) (k : Nat) : (grow k a).trim = a.trim := rfl

def before (a : Item) : Trace := if a.port = .s then [(a.site, !a.bit)] else []
def after (b : Item) : Trace :=
  if b.port = .s ∨ b.port = .d then [(b.site, b.bit)] else []

theorem emitted_growth (a b : Item) (k : Nat) :
    emitted (grow k a) (grow k b) =
      before a ++ a.gap ++ dots (copies a.period k) ++ after b := by
  change before a ++ (a.gap ++ dots (copies a.period k)) ++ after b = _
  simp only [append_assoc]

theorem emitted_marks (a b : Item) (k : Nat) :
    marked (emitted (grow k a) (grow k b)) =
      marked (before a) ++ marked a.gap ++ copies a.period k ++ marked (after b) := by
  rw [emitted_growth, marked_append, marked_append, marked_append, marked_dots]

theorem empty_growth {a b : Item} {k : Nat}
    (h : marked (emitted (grow k a) (grow k b)) = []) :
    emitted (grow k a) (grow k b) = emitted a b := by
  rw [emitted_marks] at h
  simp only [append_eq_nil_iff] at h
  have hg : a.period = [] := by rw [Item.period, h.1.1.2]; rfl
  rw [emitted_growth, hg, copies_nil]
  change before a ++ a.gap ++ [] ++ after b = _
  rw [append_nil]
  rfl

theorem move_repetitions {u v w t : Word} (eq : u ++ w ++ v = u ++ v ++ t) (k : Nat) :
    u ++ copies w k ++ v = u ++ v ++ copies t k := by
  have commute : w ++ v = v ++ t := by
    rw [append_assoc, append_assoc] at eq
    exact append_cancel_left eq
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, copies, ← append_assoc, append_assoc _ w, commute,
      ← append_assoc, ih, append_assoc]

theorem repeat_marks {a b : Item} {base triple : Word}
    (h₀ : marked (emitted a b) = base)
    (h₁ : marked (emitted (grow 1 a) (grow 1 b)) = base ++ triple)
    (k : Nat) :
    marked (emitted (grow k a) (grow k b)) = base ++ copies triple k := by
  have start : marked (before a) ++ marked a.gap ++ marked (after b) = base := by
    rw [← h₀, ← marked_append, ← marked_append]
    rfl
  rw [emitted_marks, ← start] at h₁ ⊢
  simpa only [copies, nil_append] using
    move_repetitions (u := marked (before a) ++ marked a.gap) (v := marked (after b))
      (w := a.period) (t := triple) (by simpa only [copies, nil_append] using h₁) k

theorem gap_grows (f : Frame) (rev : Bool) (i n k : Nat) (h : 3 ≤ n) :
    dots ((Strip.bank rev i (n + 3*k)).map f.f) =
      dots ((Strip.bank rev i n).map f.f) ++
      dots (copies (lastPart ((Strip.bank rev i n).map f.f) 3) k) := by
  rw [(Strip.bank_steps rev i k h).1, map_append, map_copies, map_lastPart]
  simp [dots]

theorem grow_relabel (f : Frame) (a : Item) (k : Nat) :
    grow k (a.rename f) = (grow k a).rename f := by
  have mark : marked (a.rename f).gap = (marked a.gap).map f.f := by
    change marked (a.gap.map (fun w => (f.f w.1,w.2))) = _
    induction a.gap with
    | nil => rfl
    | cons w ws ih =>
      obtain ⟨x,b⟩ := w
      cases b with
      | false => exact ih
      | true =>
        change f.f x :: marked (ws.map (fun w => (f.f w.1,w.2))) = f.f x :: _
        rw [ih]
        rfl
  have per : (a.rename f).period = a.period.map f.f := by
    rw [Item.period, mark, Item.period, map_lastPart]
  rw [grow, per, ← map_copies, grow]
  simp only [Item.rename, dots, map_append, map_map]
  rfl

theorem expand_even {m : Nat} (hm : 14 ≤ m) (k : Nat) (rev : Bool) :
    evenGap (m+6*k) rev =
      evenGap m rev ++ copies (lastPart (evenGap m rev) 3) k := by
  unfold evenGap
  rw [show (m+6*k-1)/2 = (m-1)/2+3*k by omega]
  exact (Strip.bank_steps rev 2 k (by omega)).1

theorem expand_odd {m : Nat} (hm : 14 ≤ m) (k : Nat) (rev : Bool) :
    oddGap (m+6*k) rev =
      oddGap m rev ++ copies (lastPart (oddGap m rev) 3) k := by
  unfold oddGap
  rw [show (m+6*k-2)/2 = (m-2)/2+3*k by omega]
  exact (Strip.bank_steps rev 3 k (by omega)).1

theorem grow_tip (a b c : Letter) (i : Fin 3) (w : Word) (k : Nat) :
    grow k (tip a b c i w) = tip a b c i (w ++ copies (lastPart w 3) k) := by
  simp only [grow, Item.period, tip, marked_dots]
  simp [dots]

theorem grow_shoulder (a b c d : Letter) (s : Bool) (w : Word) (k : Nat) :
    grow k (shoulder a b c d s w) =
    shoulder a b c d s (w ++ copies (lastPart w 3) k) := by
  simp only [grow, Item.period, shoulder, marked_dots]
  simp [dots]

theorem grow_strip {m : Nat} (hm : 14 ≤ m) (k : Nat) (rev : Bool)
    (l r : Fin 3) (s t : Bool) (f : Frame) :
    strip (m+6*k) rev l r s t f = (strip m rev l r s t f).map (grow k) := by
  have A : Strip.lab (m + 6*k + 1) = Strip.lab (m+1) := by
    rw [show m+6*k+1 = (m+1)+6*k by omega, Strip.periodic_index]
  have B : Strip.lab (m + 6*k - 1) = Strip.lab (m-1) := by
    rw [show m+6*k-1 = (m-1)+6*k by omega, Strip.periodic_index]
  have C : Strip.lab (m + 6*k - 2) = Strip.lab (m-2) := by
    rw [show m+6*k-2 = (m-2)+6*k by omega, Strip.periodic_index]
  have parity : (m + 6*k) % 2 = m % 2 := by omega
  have empty : lastPart [] 3 = [] := rfl
  unfold strip unlabelledStrip
  cases rev <;> by_cases p : m % 2 = 0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, parity, p, A, B, C, Strip.periodic_index,
      map_cons, map_nil, grow_relabel, grow_tip, grow_shoulder, expand_odd hm, expand_even hm,
      empty, copies_nil, append_nil]

end Negami.Physical
