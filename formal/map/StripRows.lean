import StripFinite
import StripRender

/-!
At the left tip one of the two following corners is a shoulder.
This selects the orientation of the walk and hence the order
in which the first three labels specify the frame.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} {H : Peripheral D} {x : D} {q : List (Slot D)}

theorem stripF_row (v : H.Row q) (mem : Slot.p x ∈ q)
    (tip : H.Tip x) (a : H.Shoulder (H.f x)) : Local H.tour H.unit q := by
  have cross : H.r (H.m (H.r (H.f x))) = H.m x := by rw [H.tri_mate tip.tri,H.rs]
  have h : H.Forward (H.r (H.f x)) := by
    refine ⟨a.two,by rw [H.sr]; exact (H.began a.first).1,a.clear,?_⟩
    rw [cross,H.dark_m,(H.began tip.first).2]
  have w := (H.began a.first).2
  have axes := H.tri_labels tip.tri
  have g : triple (H.label x) (H.nbr (H.r x)) (H.nbr x) :=
    ⟨Ne.symm axes.2.2,Ne.symm axes.2.1,Ne.symm axes.1⟩
  obtain ⟨F,e0,e1,e2⟩ := frame_exists g
  have l : H.LabelsF F 1 (H.r (H.f x)) := by
    refine ⟨by rw [H.lab_r,H.lab_f];exact e1.symm,(H.nbr_rf tip.tri).trans e2.symm,?_,
      by rw [cross,H.nbr_m];exact e0.symm⟩
    have u := H.tri_neighbors a.both.1 a.both.2
    rw [H.nbr_f] at u
    exact forced (F := F) (i := 0) e0.symm u
  obtain ⟨m,r,t,size,path⟩ := h.solve w l
  rw [cross,a.start] at path
  have head : H.token (.p x) = leftTip F false (H.style x) := by
    rw [tip.code,← e0,← e1,← e2]; rfl
  have arm : H.token (.p (H.f x)) = leftArm F false (H.mark (H.r (H.r (H.f x)))) := by
    rw [a.code,H.lab_f,H.nbr_f,l.near,l.far,← e0,← e1]; rfl
  exact renderF v mem size (path_cons head rfl (path.append (path_one arm tip.turn)))

theorem stripB_row (v : H.Row q) (mem : Slot.p x ∈ q)
    (tip : H.Tip x) (a : H.Shoulder (H.exposed x)) : Local H.tour H.unit q := by
  have last := (H.exposed_data tip.first).2
  rw [a.last] at last
  have next : H.exposed x = H.nextF x := by rw [nextF,← last,H.rrrr]
  have cross : H.f (H.exposed x) = H.r (H.f x) := by rw [next,H.f_nextF tip.tri]
  have h : H.Backward (H.exposed x) := by
    refine ⟨(H.began a.first).1,a.two,(H.began a.first).2,?_⟩
    rw [cross,H.rrr,H.dark_sf,tip.clear]
  obtain ⟨F,e0,e1,e2⟩ := frame_exists (H.tri_labels tip.tri)
  have l : H.LabelsB F 1 (H.exposed x) := by
    refine ⟨(H.exposed_label tip.first).trans e1.symm,?_,?_,
      by rw [cross,H.sr,H.nbr_f];exact e0.symm⟩
    · rw [next,H.r_nextF,H.tri_between tip.tri]
      exact e2.symm
    · have u := H.tri_neighbors a.both.1 a.both.2
      rw [last,H.nbr_m] at u
      exact forced (F := F) (i := 0) e0.symm ⟨u.1.symm,Ne.symm u.2⟩
  obtain ⟨m,r,t,size,path⟩ := h.solve a.clear l
  rw [cross,H.sr,tip.turn] at path
  have head : H.token (.p x) = leftTip F true (H.style x) := by
    rw [tip.code,← e0,← e1,← e2]; rfl
  have arm : H.token (.p (H.exposed x)) =
      leftArm F true (H.mark (H.r (H.r (H.exposed x)))) := by
    rw [a.code,l.site,l.far,l.near,last,H.nbr_m,← e0]; rfl
  exact renderB v mem size (path_cons head rfl (path_cons arm rfl path))

end Negami.Peripheral
