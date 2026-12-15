import ConcreteCat
import LiteralInput

/-!
Decode a candidate Table in ordinary Lean. None of these accessors is
an oracle. An out-of-range lookup defaults to zero, and no assumption
about the incoming format appears in the implication to the theorem.
-/
namespace Negami.Concrete

open Words Weights Physical

abbrev Vec := Array Nat
def raw := certificate.toUTF8

@[inline] def val (a : Vec) (i : Nat) : Nat := a[i]?.getD 0

@[inline] def nibble (n : Nat) : Nat :=
  let c := (raw[n]?.getD 0).toNat
  if c < 97 then c - 48 else c - 87

@[inline] def byte (n : Nat) := 16 * nibble (2*n) + nibble (2*n+1)
@[inline] def small (n : Nat) := byte n + 256 * byte (n+1)
@[inline] def wide (n : Nat) := small n + 65536 * small (n+2)

def tabulate (n : Nat) (f : Nat → Nat) : Vec := Id.run do
  let mut a : Vec := Array.emptyWithCapacity n
  for i in [:n] do
    a := a.push (f i)
  return a

def offsets (a : Vec) : Vec := Id.run do
  let mut b := (Array.emptyWithCapacity (a.size+1)).push 0
  let mut sum := 0
  for x in a do
    sum := sum + x
    b := b.push sum
  return b

def owners (a : Vec) : Vec := Id.run do
  let mut b := #[]
  for i in [:a.size] do
    for _ in [:val a i] do b := b.push i
  return b

def u16 (start n : Nat) : Vec := tabulate n (fun i => small (start + 2*i))
def u32 (start n : Nat) : Vec := tabulate n (fun i => wide (start + 4*i))

def blockCounts := u16 8 1245
def assignments := u16 2498 841392
def colorCounts := u16 1685282 25069
def selectors := u16 1735420 926880
def allowances := u32 3589180 35230
def angles := u32 3730100 2912340
def transfers := u32 15379460 1086557

def blockOffsets := offsets blockCounts
def colorOffsets := offsets colorCounts
def blockOwner := owners blockCounts
def colorOwner := owners colorCounts

def blockBase (i : Nat) := val blockOffsets i
def colorBase (u : Nat) := val colorOffsets u
def blockSize (i : Nat) := val blockCounts i
def colorSize (u : Nat) := val colorCounts u
def colorStart (i : Nat) := colorBase (blockBase i)
def colorWidth (i : Nat) := colorStart (i+1) - colorStart i

def blocks (i : Nat) : List Nat := List.range' (blockBase i) (blockSize i)
def colors (u : Nat) : List Nat := List.range' (colorBase u) (colorSize u)

/-- Pairs of first port codes determine which permutations can occur.
Choose the offset within such a list by a constant-size lookup table. -/
def ranks : Array Vec := changeGrid.map fun gs => Id.run do
  let mut r := Array.replicate 216 0
  for (g,j) in gs.zipIdx do r := r.setIfInBounds (frameKey g) j
  return r

def linkBase : Vec := Id.run do
  let mut a := Array.emptyWithCapacity (rows.size * rows.size)
  let mut n := 0
  for i in roots do
    for j in roots do
      a := a.push n
      n := n + (changes (code i) (code j)).length
  return a

def linkID (L : Link) : Nat :=
  let i := L.src
  let j := L.dst
  let k := pairNo (code i) (code j)
  val linkBase (i * rows.size + j) + val (ranks[k]?.getD #[]) (frameKey L.change)

def tail (L : Link) := blockBase L.src + val assignments (linkID L)

def selectorBase : Vec := offsets <| tabulate rows.size fun i =>
  blockSize i * blockSize (T.next i)

def pick (u v : Nat) : Nat :=
  let i := val blockOwner u
  let j := T.next i
  let p := (u-blockBase i) * blockSize j + (v-blockBase j)
  colorBase u + val selectors (val selectorBase i + p)

def variantCount (i : Nat) := if T.bank i then 6 else 1

def angleBase : Vec := offsets <| tabulate rows.size fun i =>
  blockSize i * colorWidth (T.next i) * variantCount i

def alpha (x y z : Nat) : Nat :=
  let u := val colorOwner x
  let i := val blockOwner u
  let j := T.next i
  let p := (u-blockBase i) * colorWidth j + (y-colorStart j)
  val angles (val angleBase i + p * variantCount i + z)

def transferBase : Vec := Id.run do
  let mut a := Array.emptyWithCapacity assignments.size
  let mut n := 0
  for L in links do
    a := a.push n
    n := n + colorSize (tail L) * colorSize (tail L.rev)
  return a.push n

def fee (L : Link) (y w : Nat) : Nat :=
  let u := val colorOwner y
  let v := val colorOwner w
  let p := (y-colorBase u) * colorSize v + (w-colorBase v)
  val transfers (val transferBase (linkID L) + p)

def B : Table where
  blocks := blocks
  colors := colors
  tail := tail
  pick := pick
  allowance := val allowances
  alpha := alpha
  fee := fee

end Negami.Concrete
