import Fans

/-!
No rotation consists entirely of dummy points.  If a shoulder occurs,
at least one of the two neighboring points is a tip.  If all points
are full, the original face uses at most three different labels even
though it carries a mark.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} {H : Peripheral D} {q : List (Slot D)} {x : D}

theorem Full.propagate (h : H.Full x) (k : H.Full (H.exposed x))
    (l : H.Full (H.exposed (H.exposed x))) :
    H.f (H.s x) = H.s (H.exposed x) ∧
    H.label (H.exposed x) = H.nbr x ∧
    H.nbr (H.exposed x) = H.nbr (H.s x) ∧
    H.nbr (H.s (H.exposed x)) = H.label x := by
  have g := (H.exposed_data h.first).2
  rw [k.last] at g
  refine ⟨by rw [H.fs,g],H.exposed_label h.first,?_,by rw [g,H.nbr_m]⟩
  have a := H.tri_neighbors (h.middle k.two) h.both.2
  have b := H.tri_neighbors k.both.1 (k.middle l.two)
  have c := H.tri_between h.both.1
  rw [← g,H.ss] at c
  rw [c] at b
  exact (opposite_unique (show opposite (H.nbr (H.r x)) (H.nbr (H.exposed x))
      from ⟨b.1.symm,Ne.symm b.2⟩)).trans (opposite_unique a).symm

theorem Row.has_tip (v : Row H q) (m : Slot.p x ∈ q) :
    ∃ t, Slot.p t ∈ q ∧ H.Tip t := by
  apply Classical.byContradiction
  intro none
  have full (y : D) (hy : Slot.p y ∈ q) : H.Full y := by
    rcases H.status (v.limit hy) with t|s|f
    · exact (none ⟨_,hy,t⟩).elim
    · rcases s.end_tip with t|t
      · exact (none ⟨_,v.side hy,t⟩).elim
      · exact (none ⟨_,v.back hy,t⟩).elim
    · exact f
  let w := [H.label x,H.nbr x,H.nbr (H.s x)]
  let P := fun d => ∃ y, d = H.s y ∧ Slot.p y ∈ q ∧ H.label y ∈ w ∧
      H.nbr y ∈ w ∧ H.nbr (H.s y) ∈ w
  have init : P (H.s x) := ⟨x,rfl,m,by simp [w]⟩
  have all : ∀ d ∈ H.face (H.s x), P d := by
    apply propagate (H.faceCycle (H.face_mem _)) (H.mem_face _) init
    rintro _ _ ⟨y,rfl,my,a,b,c⟩
    obtain ⟨e,g,i,j⟩ := (full _ my).propagate (full _ (v.side my))
      (full _ (v.side (v.side my)))
    exact ⟨_,e,v.side my,g ▸ b,i ▸ c,j ▸ a⟩
  have six := H.all_labels (H.face_mem _) (H.mem_face _) (full _ m).mark
  have sub : alphabet ⊆ w := by
    intro i _
    obtain ⟨d,md,rfl⟩ := mem_map.mp (six i)
    obtain ⟨y,rfl,_,a,_⟩ := all d (mem_filter.mp md).1
    rwa [H.lab_s]
  have e := (by decide : alphabet.Nodup).length_le_of_subset sub
  simp [alphabet,w] at e

end Negami.Peripheral
