import StripLabels
import StripBanks

/-!
Record the part of the boundary still to be read at a front.
The two endpoints stay as physical darts, so gluing the two
ends of the completed walk does not require any assumption
about the boundary being simple.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

def SolvedF (x : D) : Prop :=
  ∀ {F : Frame} {i : Nat}, H.LabelsF F i x →
  ∃ m r t, i+1 ≤ m ∧ H.Path (H.first (H.r (H.m x))) (frontF F i m r t) (H.first (H.r x))

def SolvedB (x : D) : Prop :=
  ∀ {F : Frame} {i : Nat}, H.LabelsB F i x →
  ∃ m r t, i+1 ≤ m ∧ H.Path (H.exposed x) (frontB F i m r t) (H.exposed (H.s (H.f x)))

theorem exposed_face (x : D) : H.exposed (H.f x) = H.first (H.r x) := by
  rw [exposed,H.mf]

variable {H} {x : D}

theorem Shoulder.start (h : H.Shoulder x) : H.first (H.r (H.r x)) = x := by
  rw [← h.last]; exact (H.end_data h.first).2.2

theorem Full.start (h : H.Full x) : H.first (H.s x) = x := by
  rw [← h.last]; exact (H.end_data h.first).2.2

theorem Forward.done (h : H.Forward x) (d : H.dark (H.nextF x) = false) :
    H.SolvedF x := by
  intro F i l
  obtain ⟨a,b⟩ := h.last d
  have start := a.start
  rw [H.rs] at start
  have next : H.exposed (H.s (H.m x)) = H.f x :=
    H.exposed_of b.first (b.last.trans (H.tri_edge h.tri))
  refine ⟨i+1,H.style (H.f x),H.mark (H.r (H.m x)),Nat.le_refl _,?_⟩
  rw [frontF_base,start,farPair,ite_eq_left rfl,Nat.add_sub_cancel,
    show i+1-2=i-1 by omega]
  have ac := a.code
  rw [H.lab_s,H.tri_between h.tri,H.rs,H.nbr_m,l.site,l.far,l.prior] at ac
  change H.token _ = visible (shoulder (H.nbr x) _ _ _ _) _ at ac
  rw [l.near] at ac
  have bc := b.code
  rw [H.lab_f,H.nbr_f,H.nbr_rf h.tri,l.site,l.near,l.far] at bc
  exact path_cons ac next (path_one bc (H.exposed_face x))

theorem Backward.done (h : H.Backward x) (d : H.dark (H.nextB x) = false) :
    H.SolvedB x := by
  intro F i l
  obtain ⟨a,b⟩ := h.last d
  have start : H.exposed x = H.s (H.m x) := H.exposed_of a.first (a.last.trans (H.rs _))
  have next : H.exposed (H.s (H.m x)) = H.s (H.f x) := by
    apply H.exposed_of b.first
    rw [b.last,H.rs,H.tri_edge h.tri]
  refine ⟨i+1,H.style (H.s (H.m x)),H.mark (H.r (H.f x)),Nat.le_refl _,?_⟩
  rw [frontB_base,start,farPair,ite_eq_right (by decide : ¬ false = true),Nat.add_sub_cancel,
    show i+1-2=i-1 by omega]
  have ac := a.code
  rw [H.lab_s,H.tri_between h.tri,H.rs,H.nbr_m,l.site,l.near] at ac
  change H.token _ = visible (tip (H.nbr x) _ _ _) _ at ac
  rw [l.far] at ac
  have bc := b.code
  rw [H.lab_s,H.lab_f,H.rs,H.nbr_f,H.nbr_rf h.tri,l.prior,l.site,l.near,l.far] at bc
  exact path_cons ac next (path_one bc rfl)

theorem Forward.more (h : H.Forward x) (d : H.dark (H.nextF x) = true)
    (sol : H.SolvedB (H.nextF x)) : H.SolvedF x := by
  intro F i l
  obtain ⟨m,r,t,size,path⟩ := sol (l.step h d)
  refine ⟨m,r,t,by omega,?_⟩
  have start := (h.full d).start
  rw [H.s_nextF] at start
  have tag := (h.full d).code
  rw [H.r_nextF,H.tri_no_square (H.tri_side h.tri),H.lab_nextF,l.near] at tag
  rw [H.f_nextF h.tri,H.sr,H.exposed_face] at path
  rw [frontF_step size,start]
  exact path_cons tag rfl path

theorem Backward.more (h : H.Backward x) (d : H.dark (H.nextB x) = true)
    (sol : H.SolvedF (H.nextB x)) : H.SolvedB x := by
  intro F i l
  obtain ⟨m,r,t,size,path⟩ := sol (l.step h d)
  refine ⟨m,r,t,by omega,?_⟩
  have endpt : H.first (H.r (H.nextB x)) = H.s (H.f x) := by
    rw [← (h.full d).start,H.ss]
    rfl
  have tag := (h.full d).code
  rw [H.rs,H.tri_no_square (x := H.f x) (by rw [H.tri_f,h.tri]),H.lab_s,H.lab_f,l.near] at tag
  rw [H.m_nextB h.tri,H.rs,endpt] at path
  rw [frontB_step size]
  exact path.append (path_one tag rfl)

end Negami.Peripheral
