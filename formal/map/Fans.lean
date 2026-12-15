import Kept

/-!
At the beginning of a shaded block there are respectively one, two
or three consecutive shaded sectors. The third kind has no port in
the compressed rotation.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

structure Tip (x : D) : Prop where
  first : H.begins x = true
  clear : H.dark (H.r x) = false

structure Shoulder (x : D) : Prop where
  first : H.begins x = true
  two : H.dark (H.r x) = true
  clear : H.dark (H.r (H.r x)) = false

structure Full (x : D) : Prop where
  first : H.begins x = true
  two : H.dark (H.r x) = true
  three : H.dark (H.r (H.r x)) = true

noncomputable def token := beads H.tour H.unit

theorem dark_m (x : D) : H.dark (H.m x) = H.dark (H.s x) := by
  simpa using H.dark_f (H.s x)

theorem dark_facing (x : D) : H.dark (H.s (H.m x)) = H.dark x := by
  simpa using (H.dark_m (H.m x)).symm

theorem dark_sf (x : D) : H.dark (H.s (H.f x)) = H.dark (H.r x) := H.dark_facing (H.r x)

theorem dark_rf {x : D} (h : H.tri x = true) :
    H.dark (H.r (H.f x)) = H.dark (H.r (H.r (H.m x))) := by
  rw [H.tri_edge h,H.dark_m,H.ss]

theorem dark_next {x : D} (h : H.begins x = true) :
    H.dark (H.r (H.exposed x)) = H.dark (H.r (H.r (H.m x))) := by
  have ⟨a,b⟩ := H.began h
  have w : H.dark (H.m x) = false := (H.dark_m x).trans b
  have p : H.dark (H.s (H.m x)) = true := (H.dark_facing x).trans a
  cases e : H.dark (H.r (H.r (H.m x))) <;> cases f : H.dark (H.r (H.m x)) <;>
    simp [exposed,first,w,p,H.rrr,e,f]

theorem tri_no_square {x : D} (t : H.tri x = true) : H.quad x = false := by
  have len : (H.face x).length = 3 := beq_iff_eq.mp t
  simp [quad,wheel,len]

theorem nbr_rf {x : D} (h : H.tri x = true) : H.nbr (H.r (H.f x)) = H.nbr x := by
  rw [nbr,H.tri_mate h,H.lab_s]; rfl

theorem finish_label (x : D) : H.label (H.finish x) = H.label x := by
  unfold finish
  split <;> try split <;> simp
  simp

theorem exposed_label {x : D} (h : H.begins x = true) :
    H.label (H.exposed x) = H.nbr x := by
  rw [← H.finish_label (H.exposed x),(H.exposed_data h).2]; rfl

theorem exposed_nbr {x : D} (h : H.begins x = true) :
    H.nbr (H.finish (H.exposed x)) = H.label x := by
  rw [(H.exposed_data h).2,H.nbr_m]

theorem exposed_prev {x : D} (h : H.begins x = true) :
    H.exposed (H.m (H.finish x)) = x := H.exposed_of h (by simp)

theorem status {x : D} (h : H.begins x = true) :
    H.Tip x ∨ H.Shoulder x ∨ H.Full x := by
  cases e : H.dark (H.r x) with
  | false => exact .inl ⟨h,e⟩
  | true =>
    cases g : H.dark (H.r (H.r x)) with
    | false => exact .inr (.inl ⟨h,e,g⟩)
    | true => exact .inr (.inr ⟨h,e,g⟩)

variable {H} {x y : D}

theorem Tip.last (t : H.Tip x) : H.finish x = H.r x := by simp [finish,t.clear]
theorem Shoulder.last (t : H.Shoulder x) : H.finish x = H.r (H.r x) := by
  simp [finish,t.two,t.clear]

theorem Full.last (t : H.Full x) : H.finish x = H.s x := by
  simp [finish,t.two,t.three]

theorem Full.mark (t : H.Full x) : H.mark (H.s x) = true := by
  simpa [H.no_spoke (H.began t.first).1,H.no_spoke t.two,H.no_spoke t.three]
    using H.marked_near x

theorem Tip.tri (h : H.Tip x) : H.tri x = true := H.patch_triangle h.first

theorem Shoulder.both (t : H.Shoulder x) : H.tri x = true ∧ H.tri (H.r x) = true :=
  ⟨H.patch_triangle t.first,H.tri_of_right t.two t.clear⟩

theorem Full.both (t : H.Full x) : H.tri x = true ∧ H.tri (H.r (H.r x)) = true :=
  ⟨H.patch_triangle t.first,H.tri_of_right t.three (H.began t.first).2⟩

theorem Tip.code (t : H.Tip x) :
    H.token (.p x) = visible (tip (H.label x) (H.nbr x) (H.nbr (H.r x)) (H.style x)) 2 := by
  simp [token,beads,tour,showSlot,base,unit,t.clear,Compression.visible]

theorem Shoulder.code (t : H.Shoulder x) :
    H.token (.p x) = visible (shoulder (H.label x) (H.nbr x) (H.nbr (H.r x))
      (H.nbr (H.r (H.r x))) (H.mark (H.r (H.r x)))) 4 := by
  simp [token,beads,tour,showSlot,base,unit,t.two,t.clear,Compression.visible]

theorem Full.code (t : H.Full x) :
    H.token (.p x) = spacer (if H.quad (H.r x) then 1 else 0) (H.label x) := by
  simp [token,beads,tour,showSlot,base,unit,t.two,t.three,spacer]

theorem Tip.near (t : H.Tip x) : H.begins (H.f x) = true := by
  simp [begins,H.dark_f,H.dark_sf,t.clear,(H.began t.first).1]

theorem Tip.turn (t : H.Tip x) : H.exposed (H.f x) = x := by
  simpa [t.last,f] using H.exposed_prev t.first

theorem Tip.around (t : H.Tip x) :
    H.dark (H.r (H.f x)) = H.dark (H.r (H.exposed x)) :=
  (H.dark_rf t.tri).trans (H.dark_next t.first).symm

theorem Full.middle (t : H.Full x) (next : H.dark (H.r (H.exposed x)) = true) :
    H.tri (H.r x) = true := by
  have eq : H.dark (H.r (H.f x)) = true := by
    rw [H.dark_rf t.both.1,← H.dark_next t.first,next]
  rcases (Bool.or_eq_true _ _).mp t.two with h|h
  · exact h
  have q : H.quad (H.s (H.f x)) = true := by
    rw [← H.quad_f (H.s (H.f x)),H.fs,H.mf,h]
  have m := H.not_dark (H.quad_mark q)
  simp [eq] at m

theorem Shoulder.end_tip (t : H.Shoulder x) :
    H.Tip (H.exposed x) ∨ H.Tip (H.m (H.finish x)) := by
  cases u : H.dark (H.r (H.exposed x)) with
  | false => exact .inl ⟨(H.exposed_data t.first).1,u⟩
  | true =>
    have v : H.dark (H.r (H.f x)) = true := by
      rw [H.dark_rf t.both.1,← H.dark_next t.first,u]
    have w : H.dark (H.r (H.r (H.f x))) = false := by
      have p := H.some_white (H.f x)
      simpa [H.dark_f,H.dark_sf,H.tri_dark t.both.1,v,t.two] using p
    have last : H.m (H.finish x) = H.f (H.r x) := by rw [t.last]; rfl
    have reverse := (H.ptr_back (.p x) ((H.patch_mem _).mpr t.first)).1
    refine .inr ⟨(H.patch_mem _).mp reverse,?_⟩
    rw [last,H.tri_edge t.both.2]
    change H.dark (H.m (H.s (H.f x))) = false
    rw [H.dark_m,H.ss,w]

end Negami.Peripheral
