import FastRaw
import FastDivide

/-!
# Streaming reduction

Arc generation uses folds over rules and their mask transitions. An
affordable ordinary arc has one copy in the first five tests. In the last
test each affordable step has two copies, with the layer increased by
one exactly at a close.
-/

namespace Negami.Weights.Fast

/-- An invariant retained by each step of a fold can be established
either at the beginning or at any one occurrence. -/
theorem fold_carries {α β : Type} {xs : List α} {init : β} {f : β → α → β} {P : β → Prop}
    (keep : ∀ a b, P b → P (f b a))
    (given : P init ∨ ∃ a ∈ xs, ∀ b, P (f b a)) : P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => simpa using given
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases given with h | ⟨x, hx, make⟩
    · exact Or.inl (keep a _ h)
    · rcases List.mem_cons.mp hx with rfl | tail
      · exact Or.inl (make _)
      · exact Or.inr ⟨x, tail, make⟩

theorem array_carries {α β : Type} {xs : Array α} {init : β} {f : β → α → β} {P : β → Prop}
    (keep : ∀ a b, P b → P (f b a))
    (given : P init ∨ ∃ a ∈ xs, ∀ b, P (f b a)) : P (xs.foldl f init) := by
  rw [← Array.foldl_toList]
  exact fold_carries keep (by simpa using given)

namespace Early

variable (h : Early) (many closing : Bool) (r : Raw)

@[inline] def live (e : Arc) : Bool :=
  if closing then h.closeLive e else h.final.liveArc e

@[inline] def push (out : Graph) (m : Nat × Nat) : Graph :=
  let e := r.edge m
  if h.live closing e then
    if many then (out.push (lift e 0 closing.toNat)).push (lift e 1 (1 + closing.toNat))
    else out.push e
  else out

@[inline] def block (out : Graph) (r : Raw) : Graph :=
  let head := r.rule.norm.foldl (h.push many false r) out
  if many then r.rule.close.foldl (h.push true true r) head else head

def screen (a : Input) : Graph := a.foldl (h.block many) #[]

variable {h many closing r} {e u : Arc} {out : Graph} {a : Input}

private theorem push_keeps (m : Nat × Nat) (prior : u ∈ out) :
    u ∈ h.push many closing r out m := by
  unfold push
  dsimp only
  split
  · split <;> simp [prior]
  · exact prior

private theorem block_keeps (prior : u ∈ out) : u ∈ h.block many out r := by
  unfold block
  dsimp only
  split
  · apply array_carries (P := fun xs => u ∈ xs) (fun m _ => push_keeps m)
    exact Or.inl (array_carries (P := fun xs => u ∈ xs) (fun m _ => push_keeps m)
      (Or.inl prior))
  · exact array_carries (P := fun xs => u ∈ xs) (fun m _ => push_keeps m) (Or.inl prior)

private def Copy (many closing : Bool) (e u : Arc) : Prop :=
  if many then ∃ i < 2, u = lift e i (i + closing.toNat) else u = e

private theorem push_copy {m : Nat × Nat} (live : h.live closing (r.edge m) = true)
    (copy : Copy many closing (r.edge m) u) :
    u ∈ h.push many closing r out m := by
  cases many with
  | false =>
    change u = r.edge m at copy
    simp [push, live, copy]
  | true =>
    change ∃ i < 2, u = lift (r.edge m) i (i + closing.toNat) at copy
    obtain ⟨i, hi, rfl⟩ := copy
    have alt : i = 0 ∨ i = 1 := by omega
    rcases alt with rfl | rfl <;> simp [push, live]

private theorem norm_copy (mem : e ∈ a.graph) (live : h.final.liveArc e = true)
    (copy : Copy many false e u) : u ∈ h.screen many a := by
  obtain ⟨r, hr, m, hm, rfl⟩ := Input.graph_iff.mp mem
  apply array_carries (P := fun xs => u ∈ xs) (fun _ _ => block_keeps)
  refine Or.inr ⟨r, hr, fun out => ?_⟩
  have head : u ∈ r.rule.norm.foldl (h.push many false r) out :=
    array_carries (P := fun xs => u ∈ xs) (fun m _ => push_keeps m)
      (Or.inr ⟨m, hm, fun _ => push_copy live copy⟩)
  unfold block
  dsimp only
  split
  · exact array_carries (P := fun xs => u ∈ xs) (fun m _ => push_keeps m) (Or.inl head)
  · exact head

private theorem close_copy (mem : e ∈ a.closes) (live : h.closeLive e = true)
    (copy : Copy true true e u) : u ∈ h.screen true a := by
  obtain ⟨r, hr, m, hm, rfl⟩ := Input.closes_iff.mp mem
  apply array_carries (P := fun xs => u ∈ xs) (fun _ _ => block_keeps)
  refine Or.inr ⟨r, hr, fun out => ?_⟩
  simp only [block, ↓reduceIte]
  exact array_carries (P := fun xs => u ∈ xs) (fun m _ => push_keeps m)
    (Or.inr ⟨m, hm, fun _ => push_copy live copy⟩)

theorem layers {s : Starts} (checked : h.check s true a = true) :
    h.Covered a.graph a.closes (h.screen true a) (Starts.pairs true s) := by
  refine ⟨?_, ?_, (h.double checked).2⟩
  · intro x hx live i hi
    exact norm_copy hx live (show Copy true false x _ from ⟨i, hi, rfl⟩)
  · intro x hx live i hi
    exact close_copy hx live (show Copy true true x _ from ⟨i, hi, rfl⟩)

theorem unlayered (mem : e ∈ a.graph) (live : h.final.liveArc e = true) :
    e ∈ h.screen false a := norm_copy mem live rfl

end Early

variable {g g' : Graph} {u v n : Nat} {q r : State} {pairs pairs' : Pairs}

theorem Run.mono (path : Run g u q v r n) (sub : ∀ e ∈ g, e ∈ g') :
    Run g' u q v r n := by
  induction path with
  | nil => exact .nil _ _
  | cons he _ ih => exact .cons (sub _ he) ih

theorem Clear.mono (clear : Clear g' pairs') (sub : ∀ e ∈ g, e ∈ g')
    (roots : ∀ p ∈ pairs, p ∈ pairs') : Clear g pairs :=
  fun p hp _ _ path => clear _ (roots p hp) (path.mono sub)

def screenCheck (many : Bool) (slots : Nat) (a : Input) (s : Starts) (h : Early) : Bool :=
  h.check s many a &&
    run (if many then slots * 3 else slots) (h.screen many a) (Starts.pairs many s)

variable {slots : Nat} {a : Input} {s : Starts} {h : Early}

theorem screen_ordinary (success : screenCheck false slots a s h = true) :
    Clear a.graph a.roots := by
  obtain ⟨checked, passed⟩ := Bool.and_eq_true _ _ |>.mp success
  obtain ⟨valid, roots⟩ := Early.ordinary checked
  exact valid.transfer (Clear.mono (run_sound passed)
    (fun _ he => Early.unlayered (Array.mem_filter.mp he).1 (Array.mem_filter.mp he).2)
    (fun _ hp => roots _ (Array.mem_filter.mp hp).1))

theorem screen_many (success : screenCheck true slots a s h = true) :
    NoDouble a.graph a.closes := by
  obtain ⟨checked, passed⟩ := Bool.and_eq_true _ _ |>.mp success
  exact noDouble (Early.double checked).1 (Early.layers checked) (run_sound passed)

end Negami.Weights.Fast
