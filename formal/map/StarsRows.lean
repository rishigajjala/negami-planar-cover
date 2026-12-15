import CenterLabels

/-!
Read the complete exposed rotation at a central triangle or
quadrangle and sum the contributions of its corners and tips.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} {H : Peripheral D} {a b c d : D} {q : List (Slot D)}

theorem claw_row (v : Row H q) (m : Slot.p (H.leaf a) ∈ q)
    (ha : H.Center a) (hb : H.Center b) (hc : H.Center c)
    (ab : H.turnBack a = b) (bc : H.turnBack b = c) (ca : H.turnBack c = a)
    (ta : H.tri a = true) : Local H.tour H.unit q := by
  have tb : H.tri b = true := by rw [← ab,H.tri_back,ta]
  have tc : H.tri c = true := by rw [← bc,H.tri_back,tb]
  have sx := center_step ha hb hc ab bc (k := 0) (by rw [H.tri_no_square tb];rfl)
  have sy := center_step hb hc ha bc ca (k := 0) (by rw [H.tri_no_square tc];rfl)
  have sz := center_step hc ha hb ca ab (k := 0) (by rw [H.tri_no_square ta];rfl)
  have path : H.Path (H.leaf a)
      ([H.ringPart a 0,H.ringPart b 0,H.ringPart c 0].flatMap Part.unpack) (H.leaf a) :=
    sx.append (sy.append sz)
  have o := H.tri_labels tb
  obtain ⟨_,p,r,_⟩ := after_labels ha hb ab bc
  rw [p,r] at o
  apply via_parts v.closed v.distinct m path
  · intro s ms
    simp only [mem_cons,not_mem_nil,or_false] at ms
    rcases ms with rfl|rfl
    · exact fun h => (corners ha hb ab bc).tips (congrArg Item.site h)
    · exact fun h => (corners hc ha ca ab).tips (congrArg Item.site h.symm)
  · apply ValidDisk.three (i := H.style (H.leaf a)) (j := H.style (H.leaf b))
      (k := H.style (H.leaf c)) o
      (claw_flip ha hb ab bc tb) (claw_flip hb hc bc ca tc) (claw_flip hc ha ca ab ta)
    unfold ringPart
    rw [ab,bc,ca]
    exact turn.refl _
  · simp [ringPart,endPart,Part.charge,total]

theorem square_row (v : Row H q) (m : Slot.p (H.leaf a) ∈ q)
    (ab : H.turnBack a = b) (bc : H.turnBack b = c)
    (cd : H.turnBack c = d) (da : H.turnBack d = a)
    (qa : H.quad a = true) : Local H.tour H.unit q := by
  have qb : H.quad b = true := by rw [← ab,H.quad_back,qa]
  have qc : H.quad c = true := by rw [← bc,H.quad_back,qb]
  have qd : H.quad d = true := by rw [← cd,H.quad_back,qc]
  have ha := square_center qa
  have hb := square_center qb
  have hc := square_center qc
  have hd := square_center qd
  have sx := center_step ha hb hc ab bc (k := 1) (by rw [qb];rfl)
  have sy := center_step hb hc hd bc cd (k := 1) (by rw [qc];rfl)
  have sz := center_step hc hd ha cd da (k := 1) (by rw [qd];rfl)
  have sw := center_step hd ha hb da ab (k := 1) (by rw [qa];rfl)
  have path : H.Path (H.leaf a)
      ([H.ringPart a 1,H.ringPart b 1,H.ringPart c 1,H.ringPart d 1].flatMap Part.unpack)
      (H.leaf a) := sx.append (sy.append (sz.append sw))
  have u := corners ha hb ab bc
  have t := corners hb hc bc cd
  have r := corners hc hd cd da
  have s := corners hd ha da ab
  have axes := u.abc
  apply via_parts v.closed v.distinct m path
  · intro j mj
    simp only [mem_cons,not_mem_nil,or_false] at mj
    rcases mj with rfl|rfl|rfl
    · exact fun h => u.tips (congrArg Item.site h)
    · intro eq
      have e := congrArg Item.rays eq
      change [H.label (H.turnBack a),H.label a] = [H.label (H.turnBack c),H.label c] at e
      rw [ab,cd] at e
      exact t.across (cons.inj e).1
    · exact fun h => s.tips (congrArg Item.site h.symm)
  · have alt : triple (H.label b) (H.label c) (H.label (H.leaf a)) := by
      have e := (u.diag t r s).1
      exact ⟨t.abc.1,by rw [← e]; exact Ne.symm axes.2.2,Ne.symm axes.2.1⟩
    apply ValidDisk.four (i := H.style (H.leaf a)) (j := H.style (H.leaf b))
      (k := H.style (H.leaf c)) (h := H.style (H.leaf d))
      alt (t.diag r s u) (r.diag s u t) (u.opp t r s)
      (u.repeat_tip t r s) (t.repeat_tip r s u)
    unfold ringPart
    rw [ab,bc,cd,da]
    exact turn.refl _
  · simp [ringPart,endPart,Part.charge,total]

theorem center_row {x : D} (v : Row H q) (m : Slot.p x ∈ q)
    (tip : H.Tip x) (z : H.Full (H.f x)) (y : H.Full (H.exposed x)) :
    Local H.tour H.unit q := by
  obtain ⟨a,e,h,k⟩ := tip_center tip z y
  rw [← e] at m
  rcases (Bool.or_eq_true _ _).mp h.middle with t|t
  · exact claw_row v m h k (triangle_center h k t) rfl rfl (H.back3 t) t
  · exact square_row v m rfl rfl rfl (H.back4 t) t

end Negami.Peripheral
