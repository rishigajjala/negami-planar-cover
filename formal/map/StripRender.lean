import StripSyntax

/-!
Rendering both orientations of a strip. The labels of the two tips
can agree. In that case their pairs of neighboring labels separate
the ends, so rooting at the initial occurrence is still valid.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} {H : Peripheral D} {q : List (Slot D)} {x : D}
    {F : Frame} {m : Nat} {l r : Fin 3} {s t : Bool}

private theorem tip_image (f : Frame) (a b c : Letter) (i : Fin 3) (w : Word) :
    (tip a b c i w).rename f = tip (f.f a) (f.f b) (f.f c) i (w.map f.f) := by
  simp [tip, Item.rename, dots, Function.comp_def]

private theorem arm_image (f : Frame) (a b c d : Letter) (i : Bool) (w : Word) :
    (shoulder a b c d i w).rename f =
      shoulder (f.f a) (f.f b) (f.f c) (f.f d) i (w.map f.f) := by
  simp [shoulder, Item.rename, dots, Function.comp_def]

private theorem unequal_sizes {a b c d e f g : Letter} : tip a b c l ≠ shoulder d e f g s := by
  intro h
  have t := congrArg (fun i => i.rays.length) h
  simp [tip,shoulder] at t

private theorem end_labels {i j : Nat} (size : 2 ≤ m) (near : i = 1 ∨ i = 2)
    (far : j = m ∨ j = m-1) (same : la F 0 = la F (m+1)) : la F i ≠ la F j := by
  intro e
  have a := congrArg F.g same
  have b := congrArg F.g e
  simp only [la,F.left] at a b
  have residue (u v : Nat) (eq : Strip.lab u = Strip.lab v) : u % 6 = v % 6 := by
    have small : ∀ u v : Fin 6, Strip.lab u.val = Strip.lab v.val → u.val = v.val := by decide
    have reduce (w : Nat) : Strip.lab (w % 6) = Strip.lab w := by
      apply Fin.ext
      simp only [Strip.lab]
      omega
    exact small ⟨u % 6,by omega⟩ ⟨v % 6,by omega⟩ ((reduce u).trans (eq.trans (reduce v).symm))
  have t := residue _ _ a
  have u := residue _ _ b
  omega

private theorem unequal_ends {i j : Nat} {a b : Letter} (size : 2 ≤ m)
    (near : i = 1 ∨ i = 2) (far : j = m ∨ j = m-1) :
    tip (la F 0) (la F i) a l ≠ tip (la F (m+1)) (la F j) b r := by
  intro h
  have e := congrArg Item.rays h
  exact end_labels size near far (congrArg Item.site h) (cons.inj e).1

private theorem renderF_even (v : H.Row q) (mem : Slot.p x ∈ q) (size : 2 ≤ m)
    (path : H.Path x (leftTip F false l :: (frontF F 1 m r t ++ [leftArm F false s])) x)
    (even : m % 2 = 0) : Local H.tour H.unit q := by
  let a := endPart (la F 0) (la F 2) (la F 1) l ((evenGap m false).map F.f)
  let b := armPart (la F m) (la F (m+1)) (la F (m-1)) (la F (m-2)) t
  let c := endPart (la F (m+1)) (la F (m-1)) (la F m) r ((oddGap m true).map F.f)
  let d := armPart (la F 1) (la F 0) (la F 2) (la F 3) s
  have flag : ((m-1)%2 == 1) = true := by rw [beq_iff_eq]; omega
  have cut : m-1-1 = m-2 := by omega
  have run : H.Path x ([a,b,c,d].flatMap Part.unpack) x := by
    simpa [a,b,c,d,endPart,armPart,Part.unpack,leftTip,leftArm,
      frontF,farPair,bankBeads,evenGap,oddGap,flag,cut,append_assoc] using path
  apply via_parts v.closed v.distinct mem run
  · intro p hp
    simp only [mem_cons,not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact unequal_sizes
    · exact unequal_ends size (.inr rfl) (.inr rfl)
    · exact unequal_sizes
  · apply ValidDisk.path (rev := false) (l := l) (r := r) (s := s) (t := t) (f := F) size
    have e : [a,b,c,d].map Part.render = strip m false l r s t F := by
      simp [a,b,c,d,render_end,render_arm,strip,unlabelledStrip,even,tip_image,arm_image,la]
    rw [e]
    exact turn.refl _
  · simp [a,b,c,d,endPart,armPart,Part.charge,total]


private theorem renderF_odd (v : H.Row q) (mem : Slot.p x ∈ q) (size : 2 ≤ m)
    (path : H.Path x (leftTip F false l :: (frontF F 1 m r t ++ [leftArm F false s])) x)
    (odd : m % 2 ≠ 0) : Local H.tour H.unit q := by
  let a := endPart (la F 0) (la F 2) (la F 1) l ((evenGap m false).map F.f)
  let b := endPart (la F (m+1)) (la F m) (la F (m-1)) r
  let c := armPart (la F m) (la F (m-2)) (la F (m-1)) (la F (m+1)) t ((oddGap m true).map F.f)
  let d := armPart (la F 1) (la F 0) (la F 2) (la F 3) s
  have flag : ((m-1)%2 == 1) = false := by rw [beq_eq_false_iff_ne]; omega
  have cut : m-1-1 = m-2 := by omega
  have run : H.Path x ([a,b,c,d].flatMap Part.unpack) x := by
    simpa [a,b,c,d,endPart,armPart,Part.unpack,leftTip,leftArm,
      frontF,farPair,bankBeads,evenGap,oddGap,flag,cut,append_assoc] using path
  apply via_parts v.closed v.distinct mem run
  · intro p hp
    simp only [mem_cons,not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact unequal_ends size (.inr rfl) (.inl rfl)
    · exact unequal_sizes
    · exact unequal_sizes
  · apply ValidDisk.path (rev := false) (l := l) (r := r) (s := s) (t := t) (f := F) size
    have e : [a,b,c,d].map Part.render = strip m false l r s t F := by
      simp [a,b,c,d,render_end,render_arm,strip,unlabelledStrip,odd,tip_image,arm_image,la]
    rw [e]
    exact turn.refl _
  · simp [a,b,c,d,endPart,armPart,Part.charge,total]

private theorem renderB_even (v : H.Row q) (mem : Slot.p x ∈ q) (size : 2 ≤ m)
    (path : H.Path x (leftTip F true l :: leftArm F true s :: frontB F 1 m r t) x)
    (even : m % 2 = 0) : Local H.tour H.unit q := by
  let a := endPart (la F 0) (la F 1) (la F 2) l
  let b := armPart (la F 1) (la F 3) (la F 2) (la F 0) s ((oddGap m false).map F.f)
  let c := endPart (la F (m+1)) (la F m) (la F (m-1)) r
  let d := armPart (la F m) (la F (m-2)) (la F (m-1)) (la F (m+1)) t ((evenGap m true).map F.f)
  have flag : ((m-1)%2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have cut : m-1-1 = m-2 := by omega
  have run : H.Path x ([a,b,c,d].flatMap Part.unpack) x := by
    simpa [a,b,c,d,endPart,armPart,Part.unpack,leftTip,leftArm,
      frontB,farPair,bankBeads,evenGap,oddGap,flag,cut,append_assoc] using path
  apply via_parts v.closed v.distinct mem run
  · intro p hp
    simp only [mem_cons,not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact unequal_sizes
    · exact unequal_ends size (.inl rfl) (.inl rfl)
    · exact unequal_sizes
  · apply ValidDisk.path (rev := true) (l := l) (r := r) (s := s) (t := t) (f := F) size
    have e : [a,b,c,d].map Part.render = strip m true l r s t F := by
      simp [a,b,c,d,render_end,render_arm,strip,unlabelledStrip,even,tip_image,arm_image,la]
    rw [e]
    exact turn.refl _
  · simp [a,b,c,d,endPart,armPart,Part.charge,total]

private theorem renderB_odd (v : H.Row q) (mem : Slot.p x ∈ q) (size : 2 ≤ m)
    (path : H.Path x (leftTip F true l :: leftArm F true s :: frontB F 1 m r t) x)
    (odd : m % 2 ≠ 0) : Local H.tour H.unit q := by
  let a := endPart (la F 0) (la F 1) (la F 2) l
  let b := armPart (la F 1) (la F 3) (la F 2) (la F 0) s ((oddGap m false).map F.f)
  let c := armPart (la F m) (la F (m+1)) (la F (m-1)) (la F (m-2)) t
  let d := endPart (la F (m+1)) (la F (m-1)) (la F m) r ((evenGap m true).map F.f)
  have flag : ((m-1)%2 == 0) = true := by rw [beq_iff_eq]; omega
  have cut : m-1-1 = m-2 := by omega
  have run : H.Path x ([a,b,c,d].flatMap Part.unpack) x := by
    simpa [a,b,c,d,endPart,armPart,Part.unpack,leftTip,leftArm,
      frontB,farPair,bankBeads,evenGap,oddGap,flag,cut,append_assoc] using path
  apply via_parts v.closed v.distinct mem run
  · intro p hp
    simp only [mem_cons,not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact unequal_sizes
    · exact unequal_sizes
    · exact unequal_ends size (.inl rfl) (.inr rfl)
  · apply ValidDisk.path (rev := true) (l := l) (r := r) (s := s) (t := t) (f := F) size
    have e : [a,b,c,d].map Part.render = strip m true l r s t F := by
      simp [a,b,c,d,render_end,render_arm,strip,unlabelledStrip,odd,tip_image,arm_image,la]
    rw [e]
    exact turn.refl _
  · simp [a,b,c,d,endPart,armPart,Part.charge,total]

theorem renderF (v : H.Row q) (mem : Slot.p x ∈ q) (size : 2 ≤ m)
    (path : H.Path x (leftTip F false l :: (frontF F 1 m r t ++ [leftArm F false s])) x) :
    Local H.tour H.unit q := by
  by_cases even : m % 2 = 0
  · exact renderF_even v mem size path even
  · exact renderF_odd v mem size path even

theorem renderB (v : H.Row q) (mem : Slot.p x ∈ q) (size : 2 ≤ m)
    (path : H.Path x (leftTip F true l :: leftArm F true s :: frontB F 1 m r t) x) :
    Local H.tour H.unit q := by
  by_cases even : m % 2 = 0
  · exact renderB_even v mem size path even
  · exact renderB_odd v mem size path even

end Negami.Peripheral
