import StripSyntax

/-!
An oriented strip front at site i is the angle of triangle i+1.
The front alternates between the two banks. A forward step crosses
the initial ray of its angle and a backward step crosses the final
ray. This description uses only individual darts.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

structure Forward (x : D) : Prop where
  here : H.dark x = true
  prev : H.dark (H.s x) = true
  out : H.dark (H.r x) = false
  beyond : H.dark (H.r (H.m x)) = false

structure Backward (x : D) : Prop where
  here : H.dark x = true
  prev : H.dark (H.r x) = true
  out : H.dark (H.s x) = false
  beyond : H.dark (H.r (H.r (H.f x))) = false

/-- The two possible next angles. -/
def nextF (x : D) := H.r (H.r (H.m x))
def nextB (x : D) := H.r (H.f x)

@[simp] theorem r_nextF (x : D) : H.r (H.nextF x) = H.s (H.m x) := rfl
@[simp] theorem s_nextF (x : D) : H.s (H.nextF x) = H.r (H.m x) := by simp [nextF]
@[simp] theorem s_nextB (x : D) : H.s (H.nextB x) = H.f x := by simp [nextB]
@[simp] theorem lab_nextF (x : D) : H.label (H.nextF x) = H.nbr x := by
  simp [nextF,nbr]
@[simp] theorem lab_nextB (x : D) : H.label (H.nextB x) = H.nbr (H.r x) := by
  simp [nextB]

theorem f_nextF {x : D} (t : H.tri x = true) : H.f (H.nextF x) = H.r (H.f x) := by
  change H.m (H.s (H.m x)) = _
  exact (H.tri_edge t).symm

theorem m_nextB {x : D} (t : H.tri x = true) : H.m (H.nextB x) = H.s (H.m x) :=
  H.tri_mate t

variable {H} {x : D}

theorem Forward.tri (h : H.Forward x) : H.tri x = true := H.tri_of_right h.here h.out

theorem Backward.tri (h : H.Backward x) : H.tri x = true := H.tri_of_left h.here h.out

theorem Forward.interior (h : H.Forward x) : H.dark (H.r (H.r (H.nextF x))) = true := by
  rw [H.r_nextF,H.rs,H.dark_m,h.prev]

theorem Backward.interior (h : H.Backward x) : H.dark (H.r (H.r (H.nextB x))) = true := by
  change H.dark (H.s (H.f x)) = true
  rw [H.dark_sf,h.prev]

theorem Forward.step (h : H.Forward x) (d : H.dark (H.nextF x) = true) :
    H.Backward (H.nextF x) := by
  refine ⟨d,by rw [H.r_nextF,H.dark_facing,h.here],by rw [H.s_nextF,h.beyond],?_⟩
  rw [H.f_nextF h.tri,H.rrr,H.dark_sf,h.out]

theorem Backward.step (h : H.Backward x) (d : H.dark (H.nextB x) = true) :
    H.Forward (H.nextB x) := by
  refine ⟨d,by rw [H.s_nextB,H.dark_f,h.here],h.beyond,?_⟩
  rw [H.m_nextB h.tri,H.rs,H.dark_m,h.out]

theorem Forward.full (h : H.Forward x) (d : H.dark (H.nextF x) = true) :
    H.Full (H.nextF x) := by
  have k := h.step d
  exact ⟨by simp [begins,d,h.beyond],k.prev,h.interior⟩

theorem Backward.full (h : H.Backward x) (d : H.dark (H.nextB x) = true) :
    H.Full (H.s (H.f x)) := by
  refine ⟨?_,by rw [H.rs,H.dark_f,h.here],by rw [H.rs];exact d⟩
  simp [begins,H.dark_sf,h.prev,h.beyond]

/-- The two terminal cases have opposite one- and two-angle ends. -/
theorem Forward.last (h : H.Forward x) (d : H.dark (H.nextF x) = false) :
    H.Shoulder (H.s (H.m x)) ∧ H.Tip (H.f x) := by
  have w : H.dark (H.r (H.f x)) = false := (H.dark_rf h.tri).trans d
  have k : H.dark (H.s (H.s (H.m x))) = false := by rw [H.ss]; exact d
  refine ⟨⟨?_,?_,?_⟩,⟨?_,w⟩⟩
  · simp only [begins,H.dark_facing,h.here,k]; rfl
  · rw [H.rs,H.dark_m,h.prev]
  · rw [H.rs,h.beyond]
  · simp [begins,H.dark_sf,H.dark_f,h.here,h.out]

theorem Backward.last (h : H.Backward x) (d : H.dark (H.nextB x) = false) :
    H.Tip (H.s (H.m x)) ∧ H.Shoulder (H.s (H.f x)) := by
  have w : H.dark (H.r (H.r (H.m x))) = false := (H.dark_rf h.tri).symm.trans d
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simp [begins,H.dark_facing,h.here,w]
  · rw [H.rs,H.dark_m,h.out]
  · simp [begins,H.dark_sf,h.prev,h.beyond]
  · rw [H.rs,H.dark_f,h.here]
  · rw [H.rs]; exact d

end Negami.Peripheral
