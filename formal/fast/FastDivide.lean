import FastLeaf

/-!
# Checked pruning and bisection

Distance solvers propose lower bounds. Only the checked triangle and
endpoint inequalities are used by the proofs. The residual arrays are
passed to the next branch as scratch space with no correctness assumption.
-/

namespace Negami.Weights.Fast

namespace Bounds

@[inline] def reset (d : Bounds) (u v : Nat) : Bounds :=
  ⟨(d.f.setIfInBounds u cap).setIfInBounds v cap,
   (d.b.setIfInBounds u cap).setIfInBounds v cap⟩

@[inline] def mark (d : Bounds) (p : Pair) : Bounds :=
  ⟨d.f.setIfInBounds p.1 0, d.b.setIfInBounds p.2 0⟩

structure Scan where
  f : Dist
  b : Dist
  changed : Bool

@[inline] def move (s : Scan) (e : Arc) : Scan :=
  let f := s.f
  let b := s.b
  let x := atD f e.u + e.w
  let y := atD b e.v + e.w
  let left := x < atD f e.v
  let right := y < atD b e.u
  ⟨if left then f.setIfInBounds e.v x else f,
   if right then b.setIfInBounds e.u y else b,
   s.changed || left || right⟩

def rounds (g : Graph) : Nat → Bounds → Bounds
  | 0, d => d
  | n+1, d =>
    let s := g.foldl move (Scan.mk d.f d.b false)
    let out := Bounds.mk s.f s.b
    if s.changed then rounds g n out else out

def solve (g : Graph) (pairs : Pairs) (d : Bounds) : Bounds :=
  let cleared := g.foldl (fun s e => s.reset e.u e.v) d
  let cleared := pairs.foldl (fun s p => s.reset p.1 p.2) cleared
  rounds g 80 (pairs.foldl mark cleared)

variable {d : Bounds} {g : Graph} {pairs : Pairs} {p : Pair}

theorem Valid.smaller (valid : d.Valid g pairs) :
    d.Valid (g.filter d.liveArc) (pairs.filter d.livePair) :=
  ⟨fun _ h => valid.roots _ (Array.mem_filter.mp h).1,
   fun _ h => valid.forward _ (Array.mem_filter.mp h).1,
   fun _ h => valid.backward _ (Array.mem_filter.mp h).1⟩

theorem Valid.leads (valid : d.Valid g pairs) (hp : p ∈ pairs) : Leads g p.2 d.b := by
  intro u q r n path
  have := (valid.limits path).2
  rw [(valid.roots _ hp).2] at this
  simpa using this

end Bounds

def exactPair (xs : Rows) (b : Dist) (size : Nat) (p : Pair) : Bool :=
  (visit xs b p.2 80 p.1 State.initial 0 (Array.replicate size none)).isSome

structure Work where
  d : Bounds
  rows : Rows

def leaf (g : Graph) (pairs : Pairs) (d : Bounds) (xs : Rows) : Option Work :=
  if g.all (fun e => e.u < xs.size) then
    let rows := Rows.load xs g
    let size := max 769 (min 262147 (g.size * 5 + 1))
    if pairs.all (exactPair rows d.b size) then some ⟨d, rows⟩ else none
  else none

def left (pairs : Pairs) : Pairs := pairs.extract 0 (pairs.size / 2)
def right (pairs : Pairs) : Pairs := pairs.extract (pairs.size / 2) pairs.size

def divide : Nat → Graph → Pairs → Work → Option Work
  | 0, _, _, _ => none
  | n+1, g, pairs, w =>
    let d := Bounds.solve g pairs w.d
    if d.check g pairs then
      let live := pairs.filter d.livePair
      let sub := g.filter d.liveArc
      if live.size ≤ 1 then leaf sub live d w.rows
      else
        match divide n sub (left live) ⟨d, w.rows⟩ with
        | none => none
        | some w' => divide n sub (right live) w'
    else none

def fresh (size : Nat) : Work :=
  ⟨⟨Array.replicate size cap, Array.replicate size cap⟩, Array.replicate size []⟩

def run (size : Nat) (g : Graph) (pairs : Pairs) : Bool :=
  (divide 32 g pairs (fresh size)).isSome

variable {g : Graph} {pairs : Pairs} {d : Bounds} {xs : Rows} {n : Nat} {w out : Work}

theorem leaf_sound (valid : d.Valid g pairs) (success : leaf g pairs d xs = some out) :
    Clear g pairs := by
  intro p hp r n
  unfold leaf at success
  split at success
  · next bound =>
      dsimp only at success
      split at success
      · next checked =>
          have h := Array.all_eq_true_iff_forall_mem.mp checked p hp
          unfold exactPair at h
          obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
          exact (visit_sound (Rows.covers xs g bound) (valid.leads hp) hm
            (Cache.empty _)).2
      · contradiction
  · contradiction

theorem combine (h₁ : Clear g (left pairs)) (h₂ : Clear g (right pairs)) : Clear g pairs := by
  intro p hp r n
  have split : left pairs ++ right pairs = pairs := by
    rw [left, right, Array.extract_append_extract, Nat.zero_min,
      Nat.max_eq_right (Nat.div_le_self _ _), Array.extract_size]
  rw [← split] at hp
  rcases Array.mem_append.mp hp with one | two
  · exact h₁ p one
  · exact h₂ p two

theorem divide_sound (success : divide n g pairs w = some out) : Clear g pairs := by
  induction n generalizing g pairs w out with
  | zero => contradiction
  | succ n ih =>
    rw [divide] at success
    split at success
    · next checked =>
        have valid := Bounds.valid checked
        apply valid.transfer
        dsimp only at success
        split at success
        · exact leaf_sound valid.smaller success
        · split at success
          · contradiction
          · next w' h => exact combine (ih h) (ih success)
    · contradiction

theorem run_sound {size : Nat} (success : run size g pairs = true) : Clear g pairs := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp success
  exact divide_sound h

end Negami.Weights.Fast
