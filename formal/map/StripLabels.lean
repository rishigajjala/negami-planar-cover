import StripFront

/-!
Three successive labels determine the frame. Each extension forces
exactly the opposite of the label three sites back. The fourth identity
at a front records the incoming label on the other bank.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

structure LabelsF (F : Frame) (i : Nat) (x : D) : Prop where
  site : H.label x = la F i
  near : H.nbr x = la F (i+1)
  far : H.nbr (H.r x) = la F (i+2)
  prior : H.nbr (H.r (H.m x)) = la F (i-1)

structure LabelsB (F : Frame) (i : Nat) (x : D) : Prop where
  site : H.label x = la F i
  near : H.nbr (H.r x) = la F (i+1)
  far : H.nbr x = la F (i+2)
  prior : H.nbr (H.s (H.f x)) = la F (i-1)

theorem la_flip (F : Frame) (i : Nat) : la F (i+3) = Physical.flip (la F i) := by
  have lab : Strip.lab (i+3) = Physical.flip (Strip.lab i) := by
    have lift (n : Nat) : Strip.lab (i%6+n) = Strip.lab (i+n) := by
      apply Fin.ext
      simp only [Strip.lab]
      omega
    have aux : ∀ j : Fin 6, Strip.lab (j.val+3) = Physical.flip (Strip.lab (j.val+0)) := by decide
    rw [← lift 3, ← show Strip.lab (i%6+0) = Strip.lab i from lift 0]
    exact aux ⟨i%6,by omega⟩
  unfold la
  rw [lab,frame_flip]

theorem tri_side {x : D} (t : H.tri x = true) : H.tri (H.s (H.m x)) = true := by
  rw [← H.tri_turn t,H.tri_f,H.tri_f,t]

variable {H} {x : D} {F : Frame} {i : Nat}

theorem forced {a b : Letter} (eq : a = la F i) (p : opposite a b) :
    b = la F (i+3) := by rw [la_flip,← eq]; exact opposite_unique p

theorem LabelsF.step (l : H.LabelsF F i x) (h : H.Forward x) (d : H.dark (H.nextF x) = true) :
    H.LabelsB F (i+1) (H.nextF x) := by
  refine ⟨by rw [H.lab_nextF,l.near],by rw [H.r_nextF,H.tri_between h.tri,l.far],?_,?_⟩
  · have o := H.tri_neighbors (h.step d).tri (by rw [H.r_nextF]; exact H.tri_side h.tri)
    rw [H.r_nextF,H.rs,H.nbr_m] at o
    exact forced l.site ⟨o.1.symm,Ne.symm o.2⟩
  · rw [H.f_nextF h.tri,H.sr,H.nbr_f,l.site,Nat.add_sub_cancel]

theorem LabelsB.step (l : H.LabelsB F i x) (h : H.Backward x) (d : H.dark (H.nextB x) = true) :
    H.LabelsF F (i+1) (H.nextB x) := by
  refine ⟨by rw [H.lab_nextB,l.near],H.nbr_rf h.tri |>.trans l.far,?_,?_⟩
  · have o := H.tri_neighbors (x := H.f x) (by rw [H.tri_f,h.tri]) (h.step d).tri
    rw [H.nbr_f] at o
    exact forced l.site o
  · rw [H.m_nextB h.tri,H.rs,H.nbr_m,l.site,Nat.add_sub_cancel]

end Negami.Peripheral
