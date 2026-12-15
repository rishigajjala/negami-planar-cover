import FastScreen
import WeightGraph

/-!
# Frame and count state

Actions use a checked finite index of the label frames. At every prefix
we identify the six accumulated counts with the fixed marks read in the
initial frame. The pair bits record whether a repeatable triple missed
both labels. In the ordinary modes the counters are left at zero.
-/

namespace Negami.Weights.Fast

open Words

structure Codes where
  pool : Array Frame
  code : Frame → Nat

structure Codes.Valid (I : Codes) : Prop where
  identity : I.code Frame.one = 0
  known : ∀ p, I.pool[I.code p]? = some p

def place (x y : Letter) := 6 * x.val + y.val

def labelPairs : List (Letter × Letter) :=
  alphabet.flatMap fun x => alphabet.map (fun y => (x, y))

def flag (c : Corner) (n : Nat) (xy : Letter × Letter) : Nat :=
  if xy.1 ∈ c.triple ∨ xy.2 ∈ c.triple then n
  else n ||| (1 <<< place xy.1 xy.2)

def misses (c : Corner) : Nat :=
  if 3 ≤ c.z then labelPairs.foldl (flag c) 0 else 0

private theorem flag_keeps {c : Corner} {i n : Nat}
    (h : n.testBit i = true) (xy : Letter × Letter) :
    (flag c n xy).testBit i = true := by
  unfold flag
  split <;> simp [h]

theorem hits_of_bit {c : Corner} {x y : Letter}
    (h : (misses c).testBit (place x y) = false) :
    Hits [c] x y := by
  intro d hd zd
  obtain rfl := List.mem_singleton.mp hd
  apply Decidable.byContradiction
  intro no
  have all : ∀ i : Letter, i ∈ alphabet := by decide
  have pair : (x, y) ∈ labelPairs :=
    List.mem_flatMap.mpr ⟨x, all x, List.mem_map.mpr ⟨y, all y, rfl⟩⟩
  have on : (misses d).testBit (place x y) = true := by
    rw [misses, ite_eq_left zd]
    apply fold_carries (P := fun n : Nat => n.testBit (place x y) = true)
        (fun a _ h' => flag_keeps h' a)
    refine Or.inr ⟨_, pair, fun n => ?_⟩
    simp [flag, no]
  exact Bool.noConfusion (on.symm.trans h)

namespace State

def change (many : Bool) (frame : Nat) (c : Corner) : State :=
  if many then
    let w := c.fixed
    ⟨frame, w.count 0, w.count 1, w.count 2, w.count 3, w.count 4, w.count 5, misses c⟩
  else {frame := frame}

structure Tracks (q : State) (frame : Nat) (cs : List Corner) : Prop where
  index : q.frame = frame
  counts : ∀ x : Letter, q.count x.val = baseCount cs x
  pairs : ∀ x y : Letter, q.missed.testBit (place x y) = false → Hits cs x y

variable {q a : State} {k l : Nat} {cs ds : List Corner}

theorem blank (k : Nat) : Tracks {frame := k} k [] := by
  refine ⟨rfl, ?_, fun _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
  intro x
  simp [baseCount, count]
  split <;> rfl

theorem change_tracks (many : Bool) (k : Nat) (c : Corner) :
    Tracks (change many k c) k (if many then [c] else []) := by
  cases many with
  | false => exact blank _
  | true =>
    refine ⟨rfl, ?_, fun _ _ h => hits_of_bit h⟩
    intro x
    simp only [change, ↓reduceIte, baseCount, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    match x with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl

theorem Tracks.add (hq : Tracks q k cs) (ha : Tracks a l ds) :
    Tracks (q.add a) l (cs ++ ds) := by
  refine ⟨ha.index, ?_, ?_⟩
  · intro x
    have h : (q.add a).count x.val = q.count x.val + a.count x.val := by
      match x with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    rw [h, hq.counts, ha.counts]
    simp [baseCount, List.count_append]
  · intro x y h
    change (q.missed ||| a.missed).testBit _ = false at h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
    intro c hc
    exact (List.mem_append.mp hc).elim (hq.pairs x y h.1 c) (ha.pairs x y h.2 c)

theorem Tracks.length (h : Tracks q k cs) : q.total = visible cs := by
  have eq : baseCount cs 0 + baseCount cs 1 + baseCount cs 2 +
      baseCount cs 3 + baseCount cs 4 + baseCount cs 5 = visible cs :=
    six_counts (cs.flatMap Corner.fixed)
  rw [← h.counts, ← h.counts, ← h.counts, ← h.counts, ← h.counts, ← h.counts] at eq
  exact eq

theorem Tracks.finish (h : Tracks q 0 cs) (test : pairTest cs = true) :
    q.finish = true := by
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨beq_iff_eq.mpr h.index, List.all_eq_true.mpr ?_⟩
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply (Bool.or_eq_true _ _).mpr
  have ix := List.mem_range.mp hi
  have jy := List.mem_range.mp hj
  let x : Letter := ⟨i, ix⟩
  let y : Letter := ⟨j, Nat.lt_trans jy ix⟩
  by_cases missed : q.missed.testBit (place x y) = true
  · exact Or.inl missed
  · right
    have hit := h.pairs x y (Bool.eq_false_iff.mpr missed)
    have ne : x ≠ y := fun e => Nat.ne_of_lt jy (congrArg Fin.val e.symm)
    have le := pairTest_iff.mp test x y ne hit
    rw [← h.counts, ← h.counts, ← h.length] at le
    exact decide_eq_true le

end State

namespace Codes

variable (I : Codes)

def action (many : Bool) (g : Frame) (c : Corner) : Action :=
  I.pool.map fun p => State.change many (I.code (p.mul g)) (Corner.inFrame p c)

variable {I : Codes} {p : Frame} {q : State} {cs : List Corner}

theorem step (ok : I.Valid) (h : q.Tracks (I.code p) cs) (many : Bool) (g : Frame) (c : Corner) :
    (q.step (I.action many g c)).Tracks (I.code (p.mul g))
      (cs ++ if many then [Corner.inFrame p c] else []) := by
  rw [State.step, h.index, action, Array.getElem?_map, ok.known]
  exact h.add (State.change_tracks ..)

theorem initial (ok : I.Valid) : State.initial.Tracks (I.code Frame.one) [] := by
  rw [ok.identity]
  exact State.blank _

end Codes

end Negami.Weights.Fast
