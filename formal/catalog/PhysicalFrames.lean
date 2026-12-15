import Physical

namespace Negami.Physical

open Words List

def flip (x : Letter) : Letter := ⟨2 * axis x + (1 - x.val % 2), by unfold axis; omega⟩

theorem opposite_flip (a : Letter) : opposite a (flip a) :=
  (by unfold opposite; exact (by decide : ∀ i : Letter, axis i = axis (flip i) ∧ i ≠ flip i) a)

theorem opposite_unique {a b : Letter} (h : opposite a b) : b = flip a := by
  obtain ⟨h,ne⟩ := h
  exact (by decide : ∀ i j : Letter, axis i = axis j → i ≠ j → j = flip i) a b h ne

theorem frame_flip (p : Frame) (a : Letter) : p.f (flip a) = flip (p.f a) := by
  apply opposite_unique
  refine ⟨(p.axes _ _).mpr (opposite_flip a).1, ?_⟩
  intro h
  have t := congrArg p.g h
  rw [p.left,p.left] at t
  exact (opposite_flip a).2 t

theorem triple_frame (p : Frame) : triple (p.f 0) (p.f 2) (p.f 4) := by
  unfold triple
  simp only [ne_eq, p.axes]
  decide

theorem frame_unique {p q : Frame} (a : p.f 0 = q.f 0) (b : p.f 2 = q.f 2)
    (c : p.f 4 = q.f 4) : p = q := by
  apply Frame.ext
  have ha : p.f 1 = q.f 1 := by
    change p.f (flip 0) = q.f (flip 0)
    rw [frame_flip,frame_flip,a]
  have hb : p.f 3 = q.f 3 := by
    change p.f (flip 2) = q.f (flip 2)
    rw [frame_flip,frame_flip,b]
  have hc : p.f 5 = q.f 5 := by
    change p.f (flip 4) = q.f (flip 4)
    rw [frame_flip,frame_flip,c]
  exact fun x => match x with
    | 0 => a | 1 => ha | 2 => b | 3 => hb | 4 => c | 5 => hc

instance (a b c : Letter) : Decidable (triple a b c) := by unfold triple; infer_instance

def image (a b c : Letter) : Letter → Letter
  | 0 => a | 1 => flip a | 2 => b | 3 => flip b | 4 => c | 5 => flip c

def invImage (a b c x : Letter) : Letter :=
  if x = a then 0 else if x = flip a then 1 else
  if x = b then 2 else if x = flip b then 3 else if x = c then 4 else 5

set_option maxHeartbeats 2000000 in
private theorem frameLaws :
    ∀ a b c : Letter, triple a b c →
    (∀ i, invImage a b c (image a b c i) = i) ∧
    (∀ i, image a b c (invImage a b c i) = i) ∧
    (∀ i j, axis (image a b c i) = axis (image a b c j) ↔ axis i = axis j) := by
  decide +kernel

def frameOf (a b c : Letter) : Frame :=
  if h : triple a b c then
    ⟨image a b c, invImage a b c, (frameLaws a b c h).1, (frameLaws a b c h).2.1,
      (frameLaws a b c h).2.2⟩
  else Frame.one

theorem frameOf_spec {a b c : Letter} (h : triple a b c) :
    (frameOf a b c).f 0 = a ∧ (frameOf a b c).f 2 = b ∧ (frameOf a b c).f 4 = c := by
  rw [frameOf, dite_eq_left h]
  exact ⟨rfl,rfl,rfl⟩

theorem frame_exists {a b c : Letter} (h : triple a b c) :
    ∃ f : Frame, f.f 0 = a ∧ f.f 2 = b ∧ f.f 4 = c :=
  ⟨_, frameOf_spec h⟩

theorem frameOf_eq (f : Frame) : frameOf (f.f 0) (f.f 2) (f.f 4) = f :=
  let h := frameOf_spec (triple_frame f)
  frame_unique h.1 h.2.1 h.2.2

/-- Lexicographic order by images of 0, 2 and 4, which also orders
the full lists of images lexicographically. -/
def frames : List Frame :=
  alphabet.flatMap fun a => alphabet.flatMap fun b =>
    (alphabet.filter (fun c => decide (triple a b c))).map (frameOf a b)

theorem frames_all (p : Frame) : p ∈ frames := by
  have all : ∀ x : Letter, x ∈ alphabet := by decide
  exact mem_flatMap.mpr ⟨p.f 0, all _, mem_flatMap.mpr ⟨p.f 2, all _,
    mem_map.mpr ⟨p.f 4, mem_filter.mpr ⟨all _, decide_eq_true (triple_frame p)⟩,
      frameOf_eq p⟩⟩⟩

end Negami.Physical
