import Leaves

/-!
A triangular or quadrangular centre with a triangular face attached
at each edge. The inverse face permutation follows the order of
the exposed boundary.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

def turnBack (d : D) := H.s (H.m d)
def leaf (d : D) := H.f (H.m d)

@[simp] theorem f_back (d : D) : H.f (H.turnBack d) = d := by simp [turnBack]
@[simp] theorem back_f (d : D) : H.turnBack (H.f d) = d := by simp [turnBack]
@[simp] theorem dark_back (d : D) : H.dark (H.turnBack d) = H.dark d :=
  (H.dark_facing d)
@[simp] theorem quad_back (d : D) : H.quad (H.turnBack d) = H.quad d := by
  rw [← H.quad_f (H.turnBack d),H.f_back]
@[simp] theorem tri_back (d : D) : H.tri (H.turnBack d) = H.tri d := by
  rw [← H.tri_f (H.turnBack d),H.f_back]
@[simp] theorem r_back (d : D) : H.r (H.turnBack d) = H.m d := by simp [turnBack]
@[simp] theorem label_back (d : D) : H.label (H.turnBack d) = H.nbr d := by
  rw [turnBack,H.lab_s]; rfl

structure Center (d : D) : Prop where
  middle : H.dark d = true
  previous : H.dark (H.s d) = true
  following : H.dark (H.r d) = true

theorem back3 {d : D} (h : H.tri d = true) :
    H.turnBack (H.turnBack (H.turnBack d)) = d := by
  have z := congrArg (fun x => H.turnBack (H.turnBack (H.turnBack x))) (H.tri_close h)
  simpa using z.symm

theorem back4 {d : D} (h : H.quad d = true) :
    H.turnBack (H.turnBack (H.turnBack (H.turnBack d))) = d := by
  have z := congrArg (fun x => H.turnBack (H.turnBack (H.turnBack (H.turnBack x))))
    (H.quad_close h)
  simpa using z.symm

variable {H} {d a b c : D}

theorem Center.clear (h : H.Center d) : H.dark (H.r (H.r d)) = false := by
  have w := H.some_white d
  simpa [h.middle,h.previous,h.following] using w

theorem Center.full (h : H.Center d) : H.Full (H.s d) := by
  exact ⟨by simp [begins,h.previous,h.clear],by rw [H.rs]; exact h.middle,
    by rw [H.rs]; exact h.following⟩

theorem Center.left (h : H.Center d) : H.tri (H.s d) = true := h.full.both.1
theorem Center.right (h : H.Center d) : H.tri (H.r d) = true := H.tri_of_right h.following h.clear

theorem Center.before (h : H.Center d) (k : H.Center (H.turnBack d)) :
    H.Tip (H.leaf d) := by
  have g : H.dark (H.r (H.m d)) = false := by
    simpa using k.clear
  have l : H.dark (H.leaf d) = true := by rw [leaf,H.dark_f,H.dark_m,h.previous]
  have r : H.dark (H.s (H.leaf d)) = false := by rw [leaf,H.dark_sf,g]
  have e : H.f (H.leaf d) = H.s d := by
    have t : H.tri (H.m d) = true := by simpa using k.right
    rw [leaf,H.tri_turn t,H.mm]
  have f : H.dark (H.r (H.leaf d)) = false := by
    rw [← H.mf (H.leaf d),e,H.dark_m,H.ss,h.clear]
  exact ⟨by simp [begins,l,r],f⟩

theorem Center.f_leaf (h : H.Center d) : H.f (H.leaf d) = H.s d := by
  have t : H.tri (H.m d) = true := by
    simpa using (H.tri_f (H.s d)).trans h.left
  rw [leaf,H.tri_turn t,H.mm]

theorem Center.label_leaf (h : H.Center d) : H.label (H.leaf d) = H.nbr (H.s d) := by
  rw [← H.nbr_f (H.leaf d),h.f_leaf]

theorem Center.go_tip (h : H.Center d) (k : H.Center (H.turnBack d)) :
    H.exposed (H.s d) = H.leaf d := by simpa [h.f_leaf] using (h.before k).turn

theorem Center.go_next (_h : H.Center d) (k : H.Center (H.turnBack d)) :
    H.exposed (H.leaf d) = H.s (H.turnBack d) := by
  apply H.exposed_of k.full.first
  rw [k.full.last]
  simp [leaf,turnBack]

theorem Center.as_gap (h : H.Center d) :
    H.token (.p (H.s d)) = spacer (if H.quad d then 1 else 0) (H.label d) := by
  rw [h.full.code,H.rs,H.lab_s]

noncomputable def ringPart (H : Peripheral D) (d : D) (k : Int) :=
  endPart (H.label (H.leaf d)) (H.label (H.turnBack d)) (H.label d)
    (H.style (H.leaf d)) [H.label (H.turnBack d)] k

theorem center_step (ha : H.Center a) (hb : H.Center b) (hc : H.Center c)
    (ab : H.turnBack a = b) (bc : H.turnBack b = c)
    {k : Int} (cost : (if H.quad b then (1 : Int) else 0) = k) :
    H.Path (H.leaf a) (H.ringPart a k).unpack (H.leaf b) := by
  subst b
  subst c
  have t := (ha.before hb).edge_code (ha.go_next hb) ha.full.first (ha.go_tip hb)
  rw [H.lab_s,H.lab_s] at t
  have g := hb.as_gap
  rw [cost] at g
  exact path_cons t (ha.go_next hb) (path_one g (hb.go_tip hc))

theorem triangle_center (ha : H.Center a) (hb : H.Center (H.turnBack a))
    (h : H.tri a = true) : H.Center (H.turnBack (H.turnBack a)) := by
  refine ⟨by simp [ha.middle],?_,?_⟩
  · have g := ha.following
    have t : H.dark (H.r (H.turnBack (H.turnBack (H.turnBack a)))) = true := by
      rw [H.back3 h]; exact g
    rw [H.r_back,H.dark_m] at t
    exact t
  · rw [H.r_back,H.dark_m]; exact hb.previous

theorem square_center (h : H.quad d = true) : H.Center d :=
  ⟨H.quad_dark h,H.tri_dark (H.quad_adj h).1,H.tri_dark (H.quad_adj h).2⟩

theorem tip_center {x : D} (tip : H.Tip x) (z : H.Full (H.f x))
    (y : H.Full (H.exposed x)) :
    ∃ d, H.leaf d = x ∧ H.Center d ∧ H.Center (H.turnBack d) := by
  have f := H.exposed_data tip.first
  have g := f.2
  rw [y.last] at g
  have c : H.turnBack (H.r (H.f x)) = H.r (H.exposed x) := by
    rw [turnBack,H.tri_mate tip.tri,← g,H.ss,H.rs]
  refine ⟨H.r (H.f x),?_,⟨z.two,by rw [H.sr]; exact (H.began z.first).1,z.three⟩,?_⟩
  · rw [leaf,H.tri_mate tip.tri,H.fsm]
  · rw [c]
    exact ⟨y.two,by rw [H.sr]; exact (H.began y.first).1,y.three⟩

end Negami.Peripheral
