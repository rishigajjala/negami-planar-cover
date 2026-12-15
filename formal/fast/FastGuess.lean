import FastScreen

/-!
# Proposing the first pruning bounds

These functions are heuristics from the point of view of the proof.
The screen checks every needed inequality and verifies inclusion of
all start pairs, independently of how these arrays were obtained.
-/

namespace Negami.Weights.Fast

namespace Guess

abbrev Adj := Array (List Raw)

def starts (many : Bool) (slots : Nat) (a : Input) : Starts :=
  let s := Array.replicate slots false
  if many then
    a.foldl (fun s r =>
      r.rule.close.foldl (fun s m => s.setIfInBounds (64*r.y+m.2) true) s) s
  else
    a.foldl (fun s r => if r.rule.start then s.setIfInBounds (64*r.x) true else s) s

def records (s : Starts) : Array Nat := (Array.range s.size).filter (Starts.marked s)

def adjacency (rev : Bool) (slots : Nat) (a : Input) : Adj :=
  let init : Adj := Array.replicate (slots / 64) []
  a.foldl (fun out r =>
    if r.rule.norm.isEmpty || cap ≤ r.w then out
    else
      let x := if rev then r.y else r.x
      out.setIfInBounds x (r :: out[x]?.getD [])) init

structure Queue where
  d : Dist
  stamp : Array Nat
  next : Array Nat

@[inline] def Queue.offer (q : Queue) (gen x cost : Nat) : Queue :=
  if cost < atD q.d x then
    let d := q.d.setIfInBounds x cost
    if q.stamp[x]?.getD 0 == gen then ⟨d, q.stamp, q.next⟩
    else ⟨d, q.stamp.setIfInBounds x gen, q.next.push x⟩
  else q

@[inline] def propagate (rev : Bool) (gen m paid : Nat) (q : Queue) (r : Raw) : Queue :=
  let value := paid + r.w
  if cap ≤ value then q
  else
    let rules := if rev then r.rule.reverse else r.rule.forward
    let dst := 64 * (if rev then r.x else r.y)
    (rules[m]?.getD []).foldl (fun a v => a.offer gen (dst + v) value) q

@[inline] def neighbors (rev : Bool) (adj : Adj) (gen : Nat) (q : Queue) (x : Nat) : Queue :=
  let paid := atD q.d x
  (adj[x/64]?.getD []).foldl (propagate rev gen (x%64) paid) q

def rounds (rev : Bool) (adj : Adj) : Nat → Queue → Dist
  | 0, q => q.d
  | gen+1, q =>
    if q.next.isEmpty then q.d
    else
      let after := q.next.foldl (neighbors rev adj (gen+1)) ⟨q.d, q.stamp, #[]⟩
      rounds rev adj gen after

def relax (rev : Bool) (adj : Adj) (d : Dist) : Dist :=
  let q := (Array.range d.size).filter fun x => atD d x < cap
  rounds rev adj 80 ⟨d, Array.replicate d.size 0, q⟩

def across (rev : Bool) (a : Input) (d : Dist) : Dist :=
  a.foldl (fun out r =>
    r.rule.close.foldl (fun out m =>
      let u := 64*r.x + m.1
      let v := 64*r.y + m.2
      let x := if rev then v else u
      let y := if rev then u else v
      let cost := atD d x + r.w
      if cost < atD out y then out.setIfInBounds y cost else out) out)
    (Array.replicate d.size cap)

def zeroes (slots : Nat) (rs : Array Nat) (shift : Nat) : Dist :=
  rs.foldl (fun d x => d.setIfInBounds (x + shift) 0) (Array.replicate slots cap)

def halve (rs : Array Nat) (d : Dist) : Dist :=
  rs.foldl (fun out x => out.setIfInBounds x (atD d x / 2)) (Array.replicate d.size cap)

def suggest (many : Bool) (slots : Nat) (a : Input) (s : Starts) : Early :=
  let rs := records s
  let forward := adjacency false slots a
  let reverse := adjacency true slots a
  let f := relax false forward (zeroes slots rs 0)
  if many then
    let b := relax true reverse (across true a (zeroes slots rs 0))
    let f' := relax false forward (halve rs (across false a f))
    let b' := relax true reverse (across true a (halve rs b))
    ⟨⟨f, b⟩, ⟨f', b'⟩⟩
  else
    let b := relax true reverse (zeroes slots rs 63)
    ⟨⟨#[], #[]⟩, ⟨f, b⟩⟩

end Guess

def validate (many : Bool) (slots : Nat) (a : Input) : Bool :=
  let s := Guess.starts many slots a
  screenCheck many slots a s (Guess.suggest many slots a s)

theorem validate_ordinary {a : Input} {slots : Nat} (ok : validate false slots a = true) :
    Clear a.graph a.roots := screen_ordinary ok

theorem validate_many {a : Input} {slots : Nat} (ok : validate true slots a = true) :
    NoDouble a.graph a.closes := screen_many ok

end Negami.Weights.Fast
