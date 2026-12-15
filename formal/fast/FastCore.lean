import Std

/-!
# Weighted paths after the mask and layer expansion

The search is independent of the particular encoding of frames and masks.
Each edge acts by a small lookup table indexed by the current frame. The
lookup supplies the next frame, six count increments and a bit for each
pair missed by a possible extra period. Counts and prices use natural
numbers, including in the executable tests.
-/

namespace Negami.Weights.Fast

def cap : Nat := 3221225472

structure State where
  frame : Nat := 0
  c0 : Nat := 0
  c1 : Nat := 0
  c2 : Nat := 0
  c3 : Nat := 0
  c4 : Nat := 0
  c5 : Nat := 0
  missed : Nat := 0
  deriving DecidableEq, Inhabited, Repr

abbrev Action := Array State

namespace State

def initial : State := {}

@[inline] def count (q : State) (i : Nat) : Nat :=
  match i with
  | 0 => q.c0
  | 1 => q.c1
  | 2 => q.c2
  | 3 => q.c3
  | 4 => q.c4
  | _ => q.c5

def total (q : State) := q.c0 + q.c1 + q.c2 + q.c3 + q.c4 + q.c5

def passes (q : State) : Bool :=
  (List.range 6).all fun i => (List.range i).all fun j =>
    q.missed.testBit (6*i+j) || 3 * (q.count i + q.count j) ≤ q.total

/-- For the first five modes the count fields stay zero, so only
the frame matters. -/
def finish (q : State) : Bool := q.frame == 0 && q.passes

@[inline] def add (q a : State) : State :=
  ⟨a.frame, q.c0 + a.c0, q.c1 + a.c1, q.c2 + a.c2,
    q.c3 + a.c3, q.c4 + a.c4, q.c5 + a.c5, q.missed ||| a.missed⟩

@[inline] def step (q : State) (a : Action) : State :=
  q.add (a[q.frame]?.getD initial)

end State

structure Arc where
  u : Nat
  v : Nat
  w : Nat
  act : Action
  deriving Inhabited

abbrev Graph := Array Arc
abbrev Pair := Nat × Nat
abbrev Pairs := Array Pair
abbrev Dist := Array Nat

@[inline] def atD (d : Dist) (u : Nat) : Nat := d[u]?.getD cap

inductive Run (g : Graph) : Nat → State → Nat → State → Nat → Prop
  | nil (u : Nat) (q : State) : Run g u q u q 0
  | cons {e : Arc} {q r : State} {t n : Nat} (member : e ∈ g)
      (tail : Run g e.v (q.step e.act) t r n) :
      Run g e.u q t r (e.w + n)

/-- There is no cheap accepting continuation from a given prefix. -/
def Safe (g : Graph) (t u : Nat) (q : State) (paid : Nat) : Prop :=
  ∀ {r n}, Run g u q t r n → paid + n < cap → r.finish = true → False

def Clear (g : Graph) (pairs : Pairs) : Prop :=
  ∀ st ∈ pairs, Safe g st.2 st.1 State.initial 0

structure Bounds where
  f : Dist
  b : Dist
  deriving Inhabited

namespace Bounds

variable (d : Bounds)

@[inline] def startOK (p : Pair) : Bool :=
  atD d.f p.1 == 0 && atD d.b p.2 == 0

@[inline] def arcOK (e : Arc) : Bool :=
  atD d.f e.v ≤ atD d.f e.u + e.w && atD d.b e.u ≤ e.w + atD d.b e.v

@[inline] def livePair (p : Pair) : Bool :=
  atD d.b p.1 < cap && atD d.f p.2 < cap

@[inline] def liveArc (e : Arc) : Bool := atD d.f e.u + e.w + atD d.b e.v < cap

def check (g : Graph) (pairs : Pairs) : Bool := pairs.all d.startOK && g.all d.arcOK

structure Valid (g : Graph) (pairs : Pairs) : Prop where
  roots : ∀ p ∈ pairs, atD d.f p.1 = 0 ∧ atD d.b p.2 = 0
  forward : ∀ e ∈ g, atD d.f e.v ≤ atD d.f e.u + e.w
  backward : ∀ e ∈ g, atD d.b e.u ≤ e.w + atD d.b e.v

variable {d} {g : Graph} {pairs : Pairs}

theorem valid (h : d.check g pairs = true) : d.Valid g pairs := by
  simp only [check, Array.all_eq_true_iff_forall_mem, startOK, arcOK, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact ⟨h.1, fun e he => (h.2 e he).1, fun e he => (h.2 e he).2⟩

end Bounds

variable {d : Bounds} {g : Graph} {pairs : Pairs} {u v t c paid : Nat} {q r : State}

theorem Run.append {s : State} {n : Nat} (left : Run g u q v r c) (right : Run g v r t s n) :
    Run g u q t s (c+n) := by
  induction left with
  | nil => simpa using right
  | cons he _ ih => rw [Nat.add_assoc]; exact .cons he (ih right)

theorem Safe.more {old : Nat} (ok : Safe g t u q old) (h : old ≤ paid) : Safe g t u q paid :=
  fun path low => ok path (by omega)

namespace Bounds.Valid

theorem limits (valid : d.Valid g pairs) (path : Run g u q t r c) :
    atD d.f t ≤ atD d.f u + c ∧ atD d.b u ≤ c + atD d.b t := by
  induction path with
  | nil => simp
  | cons he _ ih =>
    have := valid.forward _ he
    have := valid.backward _ he
    omega

theorem keep (valid : d.Valid g pairs) (path : Run g u q t r c)
    (h : atD d.f u + c + atD d.b t < cap) :
    Run (g.filter d.liveArc) u q t r c := by
  induction path with
  | nil => exact .nil _ _
  | cons he tail ih =>
    have := (valid.limits tail).2
    have := valid.forward _ he
    exact .cons (Array.mem_filter.mpr ⟨he, decide_eq_true (by omega)⟩) (ih (by omega))

theorem transfer (valid : d.Valid g pairs)
    (ok : Clear (g.filter d.liveArc) (pairs.filter d.livePair)) : Clear g pairs := by
  intro st hs r n path low accept
  obtain ⟨left, right⟩ := valid.roots _ hs
  obtain ⟨f, b⟩ := valid.limits path
  have mem : st ∈ pairs.filter d.livePair := by
    apply Array.mem_filter.mpr
    exact ⟨hs, by simp only [livePair, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  exact ok _ mem (valid.keep path (by omega)) low accept

end Bounds.Valid

end Negami.Weights.Fast
