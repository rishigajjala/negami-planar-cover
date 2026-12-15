import StripSyntax

/-! Reading a strip from the left, one triangle at a time. -/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {F : Frame} {i m : Nat} {r : Fin 3} {t : Bool}

theorem append_bank (a n : Nat) :
    Strip.bank false a (n+1) = Strip.lab a :: Strip.bank false (a+2) n := by
  unfold Strip.bank
  rw [range_succ_eq_map,map_cons,map_map]
  congr 2
  funext j
  simp only [Function.comp_apply,Strip.slot,Bool.false_eq_true,↓reduceIte]
  rw [show a + 2*j.succ = a + 2 + 2*j by omega]

theorem rise (F : Frame) (a n : Nat) :
    bankBeads F false a (n+1) = spacer 0 (la F a) :: bankBeads F false (a+2) n := by
  unfold bankBeads
  rw [append_bank,map_cons,map_cons]
  rfl

theorem fall (F : Frame) (a n : Nat) :
    bankBeads F true a (n+1) = bankBeads F true (a+2) n ++ [spacer 0 (la F a)] := by
  simp [bankBeads,Strip.reverse_bank,append_bank,la]

theorem frontF_base (F : Frame) (i : Nat) (r : Fin 3) (t : Bool) :
    frontF F i (i+1) r t = farPair F (i+1) true r t := by
  rw [frontF,show i+1-i=1 by omega]
  simp [bankBeads,Strip.bank]

theorem frontB_base (F : Frame) (i : Nat) (r : Fin 3) (t : Bool) :
    frontB F i (i+1) r t = farPair F (i+1) false r t := by
  rw [frontB,show i+1-i=1 by omega]
  simp [bankBeads,Strip.bank]

theorem frontF_step (size : i + 2 ≤ m) :
    frontF F i m r t = spacer 0 (la F (i+1)) :: frontB F (i+1) m r t := by
  have a : (m-i)/2 = (m-(i+1)-1)/2+1 := by omega
  have b : (m-i-1)/2 = (m-(i+1))/2 := by omega
  have e : ((m-i)%2 == 1) = ((m-(i+1))%2 == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp; omega
  rw [frontF,frontB,a,b,e,rise,cons_append,cons_append]

theorem frontB_step (size : i + 2 ≤ m) :
    frontB F i m r t = frontF F (i+1) m r t ++ [spacer 0 (la F (i+1))] := by
  have a : (m-i)/2 = (m-(i+1)-1)/2+1 := by omega
  have b : (m-i-1)/2 = (m-(i+1))/2 := by omega
  have e : ((m-i)%2 == 0) = ((m-(i+1))%2 == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp; omega
  rw [frontF,frontB,a,b,e,fall,← append_assoc _ _ [_]]

end Negami.Peripheral
