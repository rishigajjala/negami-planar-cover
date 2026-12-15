import FastCore

/-!
# Screening segments with one close

There are two segments in the last mode. Each consists of ordinary steps
and then a closing step. For either segment, two lower bounds on the
complement can be charged in halves to its endpoints. This file proves
that both segments survive, with their full frame and count histories.
-/

namespace Negami.Weights.Fast

/-- An ordinary prefix and exactly one closing step. -/
inductive Segment (g c : Graph) : Nat → State → Nat → State → Nat → Prop
  | close {s n : Nat} {q r : State} {e : Arc}
      (first : Run g s q e.u r n) (last : e ∈ c) :
      Segment g c s q e.v (r.step e.act) (n + e.w)

def Boundary (c : Graph) (t : Nat) : Prop := ∃ e ∈ c, e.v = t

def NoDouble (g c : Graph) : Prop :=
  ∀ {u v q r n m}, Segment g c u State.initial v q n → Segment g c v q u r m →
    n + m < cap → r.finish = true → False

def lift (e : Arc) (i j : Nat) : Arc := {e with u := e.u * 3 + i, v := e.v * 3 + j}

structure Early where
  base : Bounds
  final : Bounds

namespace Early

variable (h : Early)

@[inline] def closeOK (e : Arc) : Bool :=
  atD h.base.f e.v == 0 &&
  atD h.base.b e.u ≤ e.w &&
  atD h.final.f e.v ≤ (atD h.base.f e.u + e.w) / 2 &&
  atD h.final.b e.u ≤ e.w + atD h.base.b e.v / 2

@[inline] def closeLive (e : Arc) : Bool :=
  atD h.final.f e.u + e.w + atD h.base.b e.v / 2 < cap

structure Valid (g c : Graph) : Prop where
  first : h.base.Valid g #[]
  last : h.final.Valid g #[]
  close : ∀ e ∈ c, h.closeOK e = true

/-- Only coverage is needed. Parallel copies and extra edges are allowed. -/
structure Covered (g c out : Graph) (pairs : Pairs) : Prop where
  norm : ∀ e ∈ g, h.final.liveArc e = true → ∀ i < 2, lift e i i ∈ out
  close : ∀ e ∈ c, h.closeLive e = true → ∀ i < 2, lift e i (i+1) ∈ out
  starts : ∀ v, Boundary c v → (v*3, v*3+2) ∈ pairs

end Early

variable {g c out : Graph} {pairs : Pairs} {u v w i n m : Nat}
  {p q r : State} {e : Arc} {h : Early}

theorem Segment.ends (seg : Segment g c u p v q n) : Boundary c v := by
  cases seg with
  | close _ last => exact ⟨_, last, rfl⟩

theorem Early.Valid.atClose (ok : h.Valid g c) (he : e ∈ c) :
    atD h.base.f e.v = 0 ∧ atD h.base.b e.u ≤ e.w ∧
    atD h.final.f e.v ≤ (atD h.base.f e.u + e.w) / 2 ∧
    atD h.final.b e.u ≤ e.w + atD h.base.b e.v / 2 := by
  have all := ok.close e he
  simp only [Early.closeOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at all
  exact ⟨all.1.1.1, all.1.1.2, all.1.2, all.2⟩

theorem Segment.halves (ok : h.Valid g c) (seg : Segment g c u p v q n)
    (start : Boundary c u) :
    atD h.final.f v ≤ n / 2 ∧ atD h.base.b u ≤ n := by
  obtain ⟨a, ha, rfl⟩ := start
  have zero := (ok.atClose ha).1
  cases seg with
  | close first last =>
    obtain ⟨f, b⟩ := ok.first.limits first
    obtain ⟨_, finish, source, _⟩ := ok.atClose last
    omega

theorem Run.lifted (ok : h.Valid g c) (cover : h.Covered g c out pairs)
    (path : Run g u p v q n) (layer : i < 2)
    (low : atD h.final.f u + n + atD h.final.b v < cap) :
    Run out (u*3+i) p (v*3+i) q n := by
  have retained := ok.last.keep path low
  clear path low
  induction retained with
  | nil => exact .nil _ _
  | cons he _ ih =>
    obtain ⟨mem, live⟩ := Array.mem_filter.mp he
    exact .cons (cover.norm _ mem live i layer) ih

theorem Segment.lifted (ok : h.Valid g c) (cover : h.Covered g c out pairs)
    (seg : Segment g c u p v q n) (layer : i < 2)
    (low : atD h.final.f u + n + atD h.base.b v / 2 < cap) :
    Run out (u*3+i) p (v*3+(i+1)) q n := by
  cases seg with
  | @close _ _ r e first last =>
    have f := (ok.last.limits first).1
    have b := (ok.atClose last).2.2.2
    have live : h.closeLive e = true := decide_eq_true (by omega)
    have head := first.lifted ok cover layer (by omega)
    have tail : Run out (e.u*3+i) r (e.v*3+(i+1)) (r.step e.act) (e.w + 0) :=
      .cons (cover.close _ last live i layer) (.nil _ _)
    exact head.append tail

theorem noDouble (ok : h.Valid g c) (cover : h.Covered g c out pairs)
    (clear : Clear out pairs) : NoDouble g c := by
  intro u v q r n m a b low accept
  obtain ⟨f₁, b₁⟩ := a.halves ok b.ends
  obtain ⟨f₂, b₂⟩ := b.halves ok a.ends
  have path := (a.lifted ok cover (i := 0) (by decide) (by omega)).append
    (b.lifted ok cover (i := 1) (by decide) (by omega))
  exact clear _ (cover.starts u b.ends) path (by simpa using low) accept

end Negami.Weights.Fast
