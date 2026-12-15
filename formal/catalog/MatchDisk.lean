import Growth
import ConcreteCat

/-!
Checking a physical disk uses only the rows of the geometric catalog.
The search for a particular row and frame is immaterial to the proof.
Every reported match must reproduce the port fields, words and changes
of labels on a complete circuit. For a long strip the two matches of
the marks at successive lengths imply all of them by Growth.lean.
-/

namespace Negami.Physical

open Words Weights Concrete List

structure Key where
  root : Nat
  frame : Frame
  z : Nat

namespace Key

def phase (x : Key) := T.localZ x.root x.z

def extra (x : Key) (k : Nat) := if 3 ≤ x.phase then k else 0

def corner (x : Key) (k : Nat) : Corner :=
  ⟨T.marks x.root x.phase, x.phase, x.extra k⟩

def display (x : Key) (k : Nat) := (x.corner k).actual.map x.frame.f
def plain (x : Key) := (T.word x.root x.phase).map x.frame.f
def change (x : Key) := T.exit x.root x.phase

def next (x : Key) : Key :=
  ⟨T.next x.root, x.frame.mul x.change, x.z⟩

def period (x : Key) : Word :=
  if 3 ≤ x.phase then (x.corner 0).triple.map x.frame.f else []

theorem extra_allowed (x : Key) (k : Nat) (h : x.extra k ≠ 0) : 3 ≤ x.phase := by
  by_cases h' : 3 ≤ x.phase
  · exact h'
  · exact False.elim (h (ite_eq_right h'))

theorem display_eq (x : Key) (k : Nat) :
    x.display k = x.display 0 ++ copies x.period k := by
  by_cases h : 3 ≤ x.phase
  · simp only [display, Corner.actual, corner, extra, period, h, ↓reduceIte,
      map_append, map_copies, copies, append_nil]
    rfl
  · simp only [display, corner, extra, period, h, ↓reduceIte, copies_nil, append_nil]

theorem once (x : Key) : x.display 1 = x.display 0 ++ x.period := by
  rw [display_eq x 1, copies, copies, nil_append]

end Key

abbrev Shape (d : Nat) (a : Item) (x y : Key) :=
  x.root < rows.size ∧
  T.degree x.root = d ∧
  a.trim = (first (code x.root)).rename x.frame ∧
  y.root = T.next x.root ∧
  y.z = x.z ∧
  x.z ∈ T.phases x.root ∧
  x.change = x.frame.inv.mul y.frame

abbrev Matches (d k : Nat) (a : Item) (x : Key) (b : Item) (y : Key) :=
  Shape d a x y ∧
  marked (emitted a b) = x.display k ∧
  (marked (emitted a b) = [] → (emitted a b).map Prod.fst = x.plain)

def agree (more : Bool) (d : Nat) (a : Item) (x : Key) (b : Item) (y : Key) :=
  decide (Matches d 0 a x b y) &&
  (!more || (marked (emitted (grow 1 a) (grow 1 b)) == x.display 1))

theorem agree_sound {d k : Nat} {more : Bool} {a b : Item} {x y : Key}
    (h : agree more d a x b y = true) (enough : k = 0 ∨ more = true) :
    Matches d k (grow k a) x (grow k b) y := by
  unfold agree at h
  obtain ⟨base,ext⟩ := (Bool.and_eq_true _ _).mp h
  have old : Matches d 0 a x b y := of_decide_eq_true base
  rcases enough with rfl | rfl
  · simpa only [grow_zero] using old
  obtain ⟨shape,start,empty⟩ := old
  have add : marked (emitted (grow 1 a) (grow 1 b)) = x.display 1 :=
    eq_of_beq (by simpa only [Bool.not_true, Bool.false_or] using ext)
  rw [x.once] at add
  refine ⟨shape, ?_, ?_⟩
  · rw [repeat_marks start add, x.display_eq k]
  · intro no
    have same := empty_growth no
    rw [same] at no ⊢
    exact empty no

inductive Path (d k : Nat) : Item → Key → Disk → Item → Key → Prop
  | nil (a : Item) (x : Key) : Path d k a x [] a x
  | cons {a b c : Item} {x y z : Key} {xs : Disk}
      (step : Matches d k a x b y) (tail : Path d k b y xs c z) :
      Path d k a x (a :: xs) c z

variable {d k : Nat} {a b c : Item} {x y z : Key} {us vs : Disk}

theorem Path.append (h₁ : Path d k a x us b y) (h₂ : Path d k b y vs c z) :
    Path d k a x (us ++ vs) c z := by
  induction h₁ with
  | nil => exact h₂
  | cons e _ ih => exact .cons e (ih h₂)

theorem Path.split (h : Path d k a x (us ++ vs) c z) :
    ∃ b y, Path d k a x us b y ∧ Path d k b y vs c z := by
  induction us generalizing a x with
  | nil => exact ⟨a,x,.nil _ _,h⟩
  | cons p ps ih =>
    cases h with
    | cons e tail =>
      obtain ⟨b,y,left,right⟩ := ih tail
      exact ⟨b,y,.cons e left,right⟩

def Fit (xs : Disk) := ∃ k a x, Path xs.length k a x xs a x

theorem Fit.turn (order : turn us vs) (h : Fit vs) : Fit us := by
  obtain ⟨l,r,rfl,rfl⟩ := order
  obtain ⟨k,a,x,path⟩ := h
  obtain ⟨b,y,left,right⟩ := path.split
  refine ⟨k,b,y,?_⟩
  rw [length_append, Nat.add_comm, ← length_append]
  exact right.append left

def follow (more : Bool) (d : Nat) (first : Item) (start : Key) (a : Item) (x : Key) :
    Disk → Bool
  | [] => agree more d a x first start
  | b :: xs => agree more d a x b x.next && follow more d first start b x.next xs

theorem follow_sound {more : Bool} {xs : Disk} (enough : k = 0 ∨ more = true)
    (ok : follow more d b y a x xs = true) :
    Path d k (grow k a) x ((a :: xs).map (grow k)) (grow k b) y := by
  induction xs generalizing a x with
  | nil =>
    rw [follow] at ok
    exact .cons (agree_sound ok enough) (.nil _ _)
  | cons p ps ih =>
    rw [follow] at ok
    obtain ⟨h,t⟩ := (Bool.and_eq_true _ _).mp ok
    exact .cons (agree_sound h enough) (ih t)

def rootsWithPort : Array (List Nat) :=
  (finRange 7).toArray.map fun c => roots.filter (fun i => code i == c)

def candidates (c : Code) := rootsWithPort[c.val]?.getD []

def accepts (more : Bool) (z : Nat) : Disk → Bool
  | [] => false
  | a :: xs =>
    frames.any fun f =>
      f.f 0 == a.site && f.f 2 == a.rays.headD 0 &&
      (finRange 7).any fun c =>
        (first c).rename f == a.trim &&
        (candidates c).any fun i =>
          let x : Key := ⟨i,f,z⟩
          follow more (xs.length+1) a x a x xs

theorem accepts_fit {more : Bool} {z : Nat} {xs : Disk}
    (ok : accepts more z xs = true) (enough : k = 0 ∨ more = true) :
    Fit (xs.map (grow k)) := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [accepts] at ok
    obtain ⟨f,_,h⟩ := any_eq_true.mp ok
    obtain ⟨c,_,h⟩ := any_eq_true.mp ((Bool.and_eq_true _ _).mp h).2
    obtain ⟨i,_,h⟩ := any_eq_true.mp ((Bool.and_eq_true _ _).mp h).2
    refine ⟨k,grow k a,⟨i,f,z⟩,?_⟩
    rw [length_map,length_cons]
    exact follow_sound enough h

theorem accepts_base {more : Bool} {z : Nat} {xs : Disk} (ok : accepts more z xs = true) :
    Fit xs := by
  have fit := accepts_fit (k := 0) ok (.inl rfl)
  simpa only [show grow 0 = id from funext grow_zero, map_id_fun, id_eq] using fit

end Negami.Physical
