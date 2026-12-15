import PhysicalFrames
import Nodes

/-!
One explicit choice of the finite data. A row gives the type, local
corner words, exit and class of the first port. The seven port classes
suffice because normalized labels are used. The placement proof will
check each physical disk directly, independently of the row generator.
-/

namespace Negami.Concrete

open Words Weights Physical
abbrev Code := Fin 7

def first : Code → Item
 | 0 => ⟨.b, 0, false, [2], []⟩
 | 1 => ⟨.d, 0, false, [2,4], []⟩
 | 2 => ⟨.d, 0, true, [2,4], []⟩
 | 3 => ⟨.l, 0, false, [2,4], []⟩
 | 4 => ⟨.s, 0, false, [2,4,3], []⟩
 | 5 => ⟨.s, 0, true, [2,4,3], []⟩
 | 6 => ⟨.t, 0, false, [2,4], []⟩

def frameKey (f : Frame) : Nat :=
  36 * (f.f 0).val + 6 * (f.f 2).val + (f.f 4).val

def frameNos : Array Nat := Id.run do
  let mut m := Array.replicate 216 0
  for (p,i) in frames.zipIdx do
    m := m.setIfInBounds (frameKey p) i
  return m

def frameNo (p : Frame) : Nat := frameNos[frameKey p]?.getD 0

def frameArray : Array Frame := frames.toArray
def frameAt (n : Nat) : Frame := frameArray[n]?.getD Frame.one

structure Variant where
  change : Frame
  word : Word
  marks : Word

structure Row where
  degree : Nat
  next : Nat
  portCode : Code
  long : Bool
  variants : Array Variant

def letter (n : Nat) : Letter := ⟨n % 6, Nat.mod_lt _ (by decide)⟩

def parseVariant (xs : List Nat) : Variant × List Nat :=
  let n := xs[1]?.getD 0
  let letters := (xs.drop 2).take n
  (⟨frameAt (xs.headD 0), letters.map letter,
    (letters.filter (· ≥ 6)).map letter⟩, xs.drop (2+n))

def parseRow (line : String) : Row :=
  let tokens := line.splitOn " "
  let a := tokens.map fun x => x.toNat?.getD 0
  let portCode : Code :=
    match tokens[3]?.getD "" with
    | "b" => 0
    | "d" => if a[5]?.getD 0 = 0 then 1 else 2
    | "l" => 3
    | "s" => if a[5]?.getD 0 = 0 then 4 else 5
    | _ => 6
  let start := a.drop (7 + a[6]?.getD 0)
  let (v₀,xs) := parseVariant start.tail
  let (v₁,ys) := parseVariant xs
  let (v₂,_) := parseVariant ys
  ⟨a[1]?.getD 0, a[2]?.getD 0, portCode, decide (8 ≤ a.headD 0),
    if start.headD 0 = 3 then #[v₀,v₁,v₂] else #[v₀]⟩

def rows : Array Row :=
  (((include_str "../.build/rows.txt").splitOn "\n").tail.filter (· != "")).toArray.map parseRow

def row (i : Nat) : Row := rows[i]?.getD ⟨0,0,0,false,#[]⟩
def code (i : Nat) : Code := (row i).portCode
def variant (i z : Nat) : Variant :=
  ((row i).variants[z%3]?).getD ⟨Frame.one, [], []⟩

def roots : List Nat := List.range rows.size

def portPairs : List (Code × Code) :=
  (List.finRange 7).flatMap fun i => (List.finRange 7).map (i,·)

def changeGrid : Array (List Frame) := portPairs.toArray.map fun ⟨a,b⟩ =>
  frames.filter fun g => decide (Compatible (first a) ((first b).rename g))

def pairNo (a b : Code) : Nat := a.val * 7 + b.val

def changes (a b : Code) : List Frame :=
  changeGrid[pairNo a b]?.getD []

def links : List Link :=
  roots.flatMap fun i => roots.flatMap fun j =>
    (changes (code i) (code j)).map fun g => ⟨i,j,g⟩

def T : Catalog where
  roots := roots
  next i := (row i).next
  degree i := (row i).degree
  long i := (row i).long
  bank i := (row i).variants.size == 3
  port i := (first (code i)).port
  marks i z := (variant i z).marks
  word i z := (variant i z).word
  exit i z := (variant i z).change
  links := links

theorem link_mem {L : Link} :
    L ∈ T.links ↔ L.src ∈ T.roots ∧ L.dst ∈ T.roots ∧
      L.change ∈ changes (code L.src) (code L.dst) := by
  rcases L with ⟨i,j,g⟩
  change _ ∈ links ↔ i ∈ roots ∧ j ∈ roots ∧ g ∈ changes (code i) (code j)
  unfold links
  constructor
  · intro h
    obtain ⟨i',hi',h⟩ := List.mem_flatMap.mp h
    obtain ⟨j',hj',h⟩ := List.mem_flatMap.mp h
    obtain ⟨g',hg',eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨hi',hj',hg'⟩
  · rintro ⟨hi,hj,hg⟩
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨g,hg,rfl⟩⟩⟩

end Negami.Concrete
