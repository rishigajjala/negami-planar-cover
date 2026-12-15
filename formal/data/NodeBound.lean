import Nodes

/-!
A fast witness for the node bounds. The array generator only proposes
upper bounds on the best prefix ending at each color. We verify every
one-step inequality for these arrays before using them, and then check
the return to the original color. The sum is in ℤ and every charge is
a natural number. Store a reached upper bound w as w+1, reserving zero
for colors that can be omitted.
-/

namespace Negami.Weights.Local

open List

structure Move where
  x : Nat
  y : Nat
  cost : Nat

structure Layer where
  steps : Array Move
  low : Nat
  width : Nat

structure Scores where
  low : Nat
  values : Array Nat

@[inline] def Scores.get (d : Scores) (x : Nat) : Nat :=
  if x < d.low then 0 else d.values[x - d.low]?.getD 0

@[inline] def propStep (d : Scores) (e : Move) : Nat :=
  let a := d.get e.x
  if a = 0 then 0 else a + e.cost

def propose (d : Scores) (g : Layer) : Scores := Id.run do
  let mut a := Array.replicate g.width 0
  for e in g.steps do
    let j := e.y - g.low
    let hi := propStep d e
    if a[j]?.getD 0 < hi then
      a := a.setIfInBounds j hi
  return ⟨g.low,a⟩

def run (goal : Nat) (limit : Int) : List Layer → Scores → Bool
  | [], d => decide ((d.get goal : Int) ≤ limit + 1)
  | g :: gs, d =>
    let next := propose d g
    (g.steps.all fun e => propStep d e ≤ next.get e.y) &&
      run goal limit gs next

def layer (b : Table) (t : Catalog) (z i : Nat) : Layer :=
  let steps := ((b.row t i).map (fun xy =>
    Move.mk xy.1 xy.2 (b.alpha xy.1 xy.2 (t.localZ i z) + b.allowance xy.2))).toArray
  let first := steps.foldl (fun a e => min a e.y) 35230
  let top := steps.foldl (fun a e => max a (e.y+1)) 0
  ⟨steps,first,top-first⟩

def layers (b : Table) (t : Catalog) (z i : Nat) : Nat → List Layer
  | 0 => []
  | n+1 => layer b t z i :: layers b t z (t.next i) n

def checkLayered (b : Table) (t : Catalog) (i z : Nat) : Bool :=
  let budgets := layers b t z i (t.degree i)
  (b.starts i).all fun x => run x (limit (t.degree i)) budgets ⟨x,#[1]⟩

def verify (b : Table) (t : Catalog) (seeds : List Nat) : Bool :=
  seeds.all fun i => (t.phases i).all fun z => checkLayered b t i z

variable {b : Table} {t : Catalog} {z i x y q n : Nat} {c bound : Int}

theorem move_mem (edge : (x,y) ∈ b.row t i) :
    Move.mk x y (b.alpha x y (t.localZ i z) + b.allowance y) ∈
      (layer b t z i).steps := by
  simp only [layer, List.mem_toArray]
  exact mem_map.mpr ⟨(x,y),edge,rfl⟩

theorem upper (path : b.Passage t z i x n q c) (d : Scores)
    (checked : run q bound (layers b t z i n) d = true)
    (pos : 0 < d.get x) : (d.get x : Int) + c ≤ bound + 1 := by
  induction path generalizing d with
  | nil i u =>
    rw [layers, run] at checked
    rw [Int.add_zero]
    exact of_decide_eq_true checked
  | @cons i x y n q c edge path ih =>
    rw [layers, run] at checked
    obtain ⟨valid, tail⟩ := (Bool.and_eq_true _ _).mp checked
    let e := Move.mk x y (b.alpha x y (t.localZ i z) + b.allowance y)
    let next := propose d (layer b t z i)
    have mem : e ∈ (layer b t z i).steps := move_mem edge
    have h : propStep d e ≤ next.get y :=
      of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.mp valid) _ mem)
    have step : d.get x + (b.alpha x y (t.localZ i z) + b.allowance y) ≤ next.get y := by
      change (if d.get x = 0 then 0 else
        d.get x + (b.alpha x y (t.localZ i z) + b.allowance y)) ≤ next.get y at h
      rwa [ite_eq_right (Nat.ne_of_gt pos)] at h
    have last := ih next tail (by omega)
    unfold Table.charge
    omega

theorem verify_sound {seeds : List Nat} (ok : verify b t seeds = true) :
    b.Tested t seeds := by
  intro i hi z hz x hx
  unfold verify at ok
  have valid := all_eq_true.mp (all_eq_true.mp ok i hi) z hz
  unfold checkLayered at valid
  have checked := all_eq_true.mp valid x hx
  rw [Table.returns_iff]
  intro c path
  let start : Scores := ⟨x,#[1]⟩
  have one : start.get x = 1 := by simp [start,Scores.get]
  have h := upper path start checked (by omega)
  omega

/-- Use the shortest initial color row on each successor orbit.
Coverage is checked separately, so the choice only affects running time. -/
def seeds (b : Table) (t : Catalog) : List Nat :=
  t.roots.filter fun i =>
    (t.orbit i (t.degree i)).all fun j =>
      let a := (b.starts i).length
      let c := (b.starts j).length
      a < c || (a == c && i ≤ j)

def coverage (t : Catalog) (s : List Nat) := decide (Covers t s)

theorem coverage_sound {s : List Nat} : coverage t s = true → Covers t s :=
  of_decide_eq_true

end Negami.Weights.Local
