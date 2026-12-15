import Periods

/-!
A frame takes local letters to common letters. Composition acts on the
rightmost argument first. In particular the bit numbered i in the
transported mask is the bit at the *inverse* image of i in the old mask.
-/

namespace Negami.Words

open List

structure Frame where
  f : Letter → Letter
  g : Letter → Letter
  left : ∀ i, g (f i) = i
  right : ∀ i, f (g i) = i
  axes : ∀ i j, axis (f i) = axis (f j) ↔ axis i = axis j

namespace Frame

def one : Frame := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

def inv (p : Frame) : Frame :=
  ⟨p.g, p.f, p.right, p.left, fun i j => by
    rw [← p.axes (p.g i) (p.g j), p.right, p.right]⟩

def mul (p q : Frame) : Frame :=
  ⟨p.f ∘ q.f, q.g ∘ p.g, fun i => by simp [p.left, q.left],
    fun i => by simp [p.right, q.right],
    fun i j => (p.axes _ _).trans (q.axes i j)⟩

theorem ext {p q : Frame} (h : ∀ i, p.f i = q.f i) : p = q := by
  have g : p.g = q.g := by
    funext i
    have he := congrArg p.g (h (q.g i))
    rw [p.left, q.right] at he
    exact he.symm
  have f := funext h
  cases p
  cases q
  simp only at f g
  cases f
  cases g
  rfl

@[simp] theorem one_mul (p : Frame) : one.mul p = p := ext (fun _ => rfl)
@[simp] theorem mul_one (p : Frame) : p.mul one = p := ext (fun _ => rfl)

theorem mul_assoc (p q r : Frame) : (p.mul q).mul r = p.mul (q.mul r) :=
  ext (fun _ => rfl)

@[simp] theorem inv_mul (p : Frame) : p.inv.mul p = one := ext p.left
@[simp] theorem mul_inv (p : Frame) : p.mul p.inv = one := ext p.right
@[simp] theorem inv_inv (p : Frame) : p.inv.inv = p := ext (fun _ => rfl)

theorem mul_inverse (p q : Frame) : (p.mul q).inv = q.inv.mul p.inv :=
  ext (fun _ => rfl)

theorem mem_image (p : Frame) (w : Word) (i : Letter) :
    i ∈ w.map p.f ↔ p.g i ∈ w := by
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [p.left]
  · exact fun h => ⟨p.g i, h, p.right i⟩

theorem count_image (p : Frame) (w : Word) (i : Letter) :
    (w.map p.f).count i = w.count (p.g i) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have eq : p.f x = i ↔ x = p.g i :=
      ⟨fun h => by rw [← h, p.left], fun h => by rw [h, p.right]⟩
    simp only [map_cons, count_cons, ih, beq_iff_eq, eq]

theorem balanced (p : Frame) {w : Word} (h : Balanced w) : Balanced (w.map p.f) := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, fun i => (p.count_image w i).trans (hq (p.g i))⟩

def mask (p : Frame) (U : Mask) : Mask :=
  bits ((alphabet.filter (fun x => U.getLsbD x.val)).map p.f)

theorem bit (p : Frame) (U : Mask) (i : Letter) :
    (p.mask U).getLsbD i.val = U.getLsbD (p.g i).val := by
  rw [Bool.eq_iff_iff, mask, bits_mem _ _ i.isLt, p.mem_image, mem_filter]
  exact and_iff_right ((by decide : ∀ x : Letter, x ∈ alphabet) (p.g i))

theorem mask_bits (p : Frame) (w : Word) : p.mask (bits w) = bits (w.map p.f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [p.bit _ ⟨i, hi⟩, Bool.eq_iff_iff, bits_mem _ _ (p.g ⟨i, hi⟩).isLt,
    bits_mem _ i hi, p.mem_image]

@[simp] theorem mask_zero (p : Frame) : p.mask 0 = 0 := p.mask_bits []

@[simp] theorem mask_full (p : Frame) : p.mask full = full := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [p.bit _ ⟨i, hi⟩, BitVec.getLsbD_allOnes, BitVec.getLsbD_allOnes,
    decide_eq_true (p.g ⟨i, hi⟩).isLt, decide_eq_true hi]

theorem mask_mul (p q : Frame) (U : Mask) : (p.mul q).mask U = p.mask (q.mask U) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [(p.mul q).bit _ ⟨i, hi⟩, p.bit _ ⟨i, hi⟩, q.bit]
  rfl

@[simp] theorem mask_one (U : Mask) : one.mask U = U := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact one.bit U ⟨i, hi⟩

theorem mask_injective (p : Frame) {U V : Mask} (h : p.mask U = p.mask V) : U = V := by
  simpa only [← mask_mul, inv_mul, mask_one] using congrArg p.inv.mask h

theorem mask_or (p : Frame) (U V : Mask) : p.mask (U ||| V) = p.mask U ||| p.mask V := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [p.bit _ ⟨i, hi⟩, BitVec.getLsbD_or, BitVec.getLsbD_or, p.bit _ ⟨i, hi⟩, p.bit _ ⟨i, hi⟩]

theorem mask_and (p : Frame) (U V : Mask) : p.mask (U &&& V) = p.mask U &&& p.mask V := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [p.bit _ ⟨i, hi⟩, BitVec.getLsbD_and, BitVec.getLsbD_and, p.bit _ ⟨i, hi⟩, p.bit _ ⟨i, hi⟩]

theorem mask_xor (p : Frame) (U V : Mask) : p.mask (U ^^^ V) = p.mask U ^^^ p.mask V := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [p.bit _ ⟨i, hi⟩, BitVec.getLsbD_xor, BitVec.getLsbD_xor, p.bit _ ⟨i, hi⟩, p.bit _ ⟨i, hi⟩]

end Frame

variable {u v w : Word} {U V : Mask} {n : Nat}

theorem map_lastPart (f : Letter → Letter) (w : Word) (n : Nat) :
    (lastPart w n).map f = lastPart (w.map f) n := by simp [lastPart]

theorem map_copies (f : Letter → Letter) (w : Word) (n : Nat) :
    (copies w n).map f = copies (w.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, copies, map_append, ih]

/-- Frame permutations preserve the three exact mask rules. -/
theorem Step.inFrame (s : Step U w V n) (p : Frame) :
    Step (p.mask U) (w.map p.f) (p.mask V) n := by
  cases s with
  | start j bound =>
    rw [p.mask_zero, p.mask_bits, map_lastPart]
    exact .start j (by rwa [length_map])
  | @through w U ne proper short disj partialMask =>
    rw [p.mask_or, p.mask_bits]
    refine .through ?_ ?_ (by rwa [length_map]) ?_ ?_
    · exact fun he => ne (p.mask_injective (he.trans p.mask_zero.symm))
    · exact fun he => proper (p.mask_injective (he.trans p.mask_full.symm))
    · rw [← p.mask_bits, ← p.mask_and, disj, p.mask_zero]
    · rw [← p.mask_bits, ← p.mask_or]
      exact fun he => partialMask (p.mask_injective (he.trans p.mask_full.symm))
  | close j k pos pre suf fit =>
    rw [p.mask_xor, p.mask_full, p.mask_bits, map_take, p.mask_bits, map_lastPart]
    exact .close j k pos (by rwa [length_map]) (by rwa [length_map]) (by rwa [length_map])

theorem Periodic.map (h : Periodic w) (f : Letter → Letter) : Periodic (w.map f) := by
  intro i hi j hj eq
  rw [getElem_map, getElem_map, h i _ j _ eq]

theorem Spaced.inFrame (h : Spaced w) (p : Frame) : Spaced (w.map p.f) := by
  intro i hi j hj lt near
  rw [getElem_map, getElem_map, Ne, p.axes]
  exact h i _ j _ lt near

namespace Corner

def inFrame (p : Frame) (c : Corner) : Corner := { c with marks := c.marks.map p.f }

theorem triple_inFrame (p : Frame) (c : Corner) :
    (inFrame p c).triple = c.triple.map p.f := (map_lastPart p.f c.marks 3).symm

theorem fixed_inFrame (p : Frame) (c : Corner) :
    (inFrame p c).fixed = c.fixed.map p.f := by
  simp only [fixed, triple_inFrame]
  change (if 3 ≤ c.z then c.marks.map p.f ++ c.triple.map p.f else c.marks.map p.f) = _
  split <;> simp

theorem actual_inFrame (p : Frame) (c : Corner) :
    (inFrame p c).actual = c.actual.map p.f := by
  rw [actual, actual, fixed_inFrame, triple_inFrame, map_append, map_copies]
  rfl

theorem Checked.inFrame {c : Corner} (h : c.Checked) (p : Frame) :
    (Corner.inFrame p c).Checked := by
  refine ⟨?_, h.allowed, ?_, ?_⟩
  · intro hz
    change 3 ≤ (c.marks.map p.f).length
    rw [length_map]
    exact h.bank hz
  · rw [fixed_inFrame]
    exact h.period.map p.f
  · rw [fixed_inFrame]
    exact h.spacing.inFrame p

theorem one_inFrame (c : Corner) : inFrame Frame.one c = c := by
  simp [inFrame, Frame.one]

theorem mul_inFrame (p q : Frame) (c : Corner) :
    inFrame (p.mul q) c = inFrame p (inFrame q c) := by
  simp [inFrame, Frame.mul]

end Corner

end Negami.Words
