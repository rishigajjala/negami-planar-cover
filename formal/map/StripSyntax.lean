import Leaves

/-!
The unvisited part of a strip rotation consists of two banks
separated by the far tip and shoulder. At position i the two
orientations determine which parity appears on the outgoing bank.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

def la (F : Frame) (i : Nat) : Letter := F.f (Strip.lab i)

def leftTip (F : Frame) (rev : Bool) (l : Fin 3) : Bead :=
  if rev then visible (tip (la F 0) (la F 1) (la F 2) l) 2
  else visible (tip (la F 0) (la F 2) (la F 1) l) 2

def leftArm (F : Frame) (rev s : Bool) : Bead :=
  if rev then visible (shoulder (la F 1) (la F 3) (la F 2) (la F 0) s) 4
  else visible (shoulder (la F 1) (la F 0) (la F 2) (la F 3) s) 4

def farPair (F : Frame) (m : Nat) (forward : Bool) (r : Fin 3) (t : Bool) : List Bead :=
  let R := la F (m+1)
  let X := la F m
  let Y := la F (m-1)
  let Z := la F (m-2)
  if forward then [visible (shoulder X R Y Z t) 4, visible (tip R Y X r) 2]
  else [visible (tip R X Y r) 2, visible (shoulder X Z Y R t) 4]

def bankBeads (F : Frame) (rev : Bool) (a n : Nat) : List Bead :=
  ((Strip.bank rev a n).map F.f).map (spacer 0)

def frontF (F : Frame) (i m : Nat) (r : Fin 3) (t : Bool) : List Bead :=
  bankBeads F false (i+1) ((m-i)/2) ++
    farPair F m ((m-i)%2 == 1) r t ++
    bankBeads F true (i+2) ((m-i-1)/2)

def frontB (F : Frame) (i m : Nat) (r : Fin 3) (t : Bool) : List Bead :=
  bankBeads F false (i+2) ((m-i-1)/2) ++
    farPair F m ((m-i)%2 == 0) r t ++
    bankBeads F true (i+1) ((m-i)/2)

end Negami.Peripheral
