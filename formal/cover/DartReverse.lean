import DartProfit

/-!
The third label across a ring edge is forced. At its terminal site,
three sectors are unmarked and the remaining one contains the spoke.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {G : Drawing R}
    {a : List D} {x y z : D}

def Drawing.tip (G : Drawing R) (x : D) := G.f (G.mate x)
def Drawing.last (G : Drawing R) (x : D) := G.f (G.tip x)

/-- Data at the reverse triangle of the edge ending at x. -/
structure ReverseTri (G : Drawing R) (x : D) : Prop where
  dart : x ∈ R.darts
  base : R.mark (G.mate x) = false
  mid : R.mark (G.tip x) = false
  last : R.mark (G.last x) = false
  close : G.f (G.last x) = G.mate x

theorem Ring.back_tri (h : Ring G a) (best : G.Best) (hx : x ∈ a) : ReverseTri G x := by
  obtain ⟨b,hb,mx,hb3,dark⟩ := h.opposite best hx
  have path := G.f_cycles.cycle _ hb
  have cl := cycle_closed path
  exact ⟨h.sub hx, dark _ mx, dark _ (cl mx), dark _ (cl (cl mx)),
    cycle_three path mx hb3⟩

theorem Ring.after_dark (h : Ring G a) (best : G.Best) (hx : x ∈ a) :
    R.mark (R.rot x) = false := by
  rw [← G.f_back (h.sub hx) (h.dark _ hx)]
  exact (h.back_tri best (h.next hx)).base

private theorem third_axis (a b c d : Letter)
    (ab : axis a ≠ axis b) (ac : axis a ≠ axis c) (cb : axis c ≠ axis b)
    (bd : axis b ≠ axis d) (da : axis d ≠ axis a) : axis d = axis c := by
  unfold axis at *
  omega

private theorem other_end : ∀ a b c : Letter,
    axis a = axis c → axis b = axis c → a ≠ c → b ≠ c → a = b := by decide

namespace ReverseTri

theorem base_mem (t : ReverseTri G x) : G.mate x ∈ R.darts := G.inside t.dart

theorem tip_mem (t : ReverseTri G x) : G.tip x ∈ R.darts := G.f_mem t.base_mem

theorem last_mem (t : ReverseTri G x) : G.last x ∈ R.darts := G.f_mem t.tip_mem

theorem rotate (t : ReverseTri G x) : R.rot (G.last x) = x := by
  rw [← G.f_back t.last_mem t.last,t.close,G.reverse _ t.dart]

theorem last_label (t : ReverseTri G x) : R.label (G.last x) = R.label x := by
  rw [← R.same _ t.last_mem,t.rotate]

theorem tip_entry (t : ReverseTri G x) :
    R.label (G.mate (G.tip x)) = R.label (G.mate x) := by
  unfold Drawing.tip
  rw [G.f_back t.base_mem t.base,R.same _ t.base_mem]

theorem last_entry (t : ReverseTri G x) :
    R.label (G.mate (G.last x)) = R.label (G.tip x) := by
  unfold Drawing.last
  rw [G.f_back t.tip_mem t.mid,R.same _ t.tip_mem]

theorem tip_diff (t : ReverseTri G x) :
    axis (R.label (G.tip x)) ≠ axis (R.label x) := by
  have e : axis (R.label (G.tip x)) ≠ axis (R.label (G.last x)) :=
    G.f_axis t.tip_mem t.mid
  rwa [t.last_label] at e

theorem third (t : ReverseTri G x) (h : Ring G a) (hx : x ∈ a) :
    axis (R.label (G.tip x)) = axis (R.label (G.f x)) := by
  have e : axis (R.label (G.f x)) ≠ axis (R.label (G.mate x)) := by
    rw [h.entry hx]
    exact G.f_axis (G.f_mem t.dart) (h.dark _ (h.next hx))
  exact third_axis (R.label x) (R.label (G.mate x)) _ _ (G.across _ t.dart)
    (G.f_axis t.dart (h.dark _ hx)) e (G.f_axis t.base_mem t.base) t.tip_diff

theorem other (t : ReverseTri G x) (dark : R.mark x = false) :
    R.label (G.tip x) ≠ R.label (G.f x) := by
  intro e
  obtain ⟨v,hv,m⟩ := R.vertices.locate t.last_mem
  have cl := cycle_closed (R.vertices.cycle _ hv)
  have mx : x ∈ v := t.rotate ▸ cl m
  have eq : R.label (G.mate (G.last x)) = R.label (G.mate (R.rot x)) := by
    rw [t.last_entry,e,G.f_dark t.dart dark]
    rfl
  have ne := map_inj (G.distinct _ hv) m (cl mx) eq
  exact R.two_ne t.dart (by rw [← ne,t.rotate])

theorem preceding (t : ReverseTri G x) (dark : R.mark x = false)
    (next : R.mark (R.rot x) = false) (hz : z ∈ R.darts) (dz : R.mark z = false)
    (e : R.rot z = G.last x) : False := by
  apply R.no_four hz dz
  · rw [e,t.last]
  · rw [e,t.rotate,dark]
  · rw [e,t.rotate,next]

theorem outside (t : ReverseTri G x) (h : Ring G a) (hx : x ∈ a) :
    G.tip x ∉ a ∧ G.last x ∉ a := by
  have notip : G.tip x ∉ a :=
    fun k => h.mate_out hx ((G.f_cycles.stable h.face _ t.base_mem).mpr k)
  exact ⟨notip,fun k => notip ((G.f_cycles.stable h.face _ t.tip_mem).mpr k)⟩

end ReverseTri

namespace Switch

variable (S : Switch G a)

theorem tip_leap (best : G.Best) (hx : x ∈ S.cuts) :
    R.label (G.tip (G.leap x)) = R.label (G.tip x) := by
  have mx := S.sub hx
  have my := S.sub (S.forward hx)
  have t := S.ring.back_tri best mx
  have u := S.ring.back_tri best my
  have e := (S.ring.same_phase mx my (S.leap_label hx)).1
  exact other_end _ _ _ ((u.third S.ring my).trans (congrArg axis e))
    (t.third S.ring mx) (fun k => u.other (S.ring.dark _ my) (k.trans e.symm))
    (t.other (S.ring.dark _ mx))

/-- The reverse triangles concatenate into one or more central circuits. -/
theorem reverse_path (best : G.Best) (hx : x ∈ S.cuts) :
    S.step (G.mate x) = G.tip x ∧ S.step (G.tip x) = G.last x ∧
      S.step (G.last x) = G.mate (G.leap x) := by
  have mx := S.sub hx
  have t := S.ring.back_tri best mx
  obtain ⟨tv,tw⟩ := t.outside S.ring mx
  refine ⟨S.step_free t.base_mem (fun k => tv (S.sub k)) ?_,
    S.step_free t.tip_mem (fun k => tw (S.sub k)) ?_,S.step_out t.last_mem hx t.close⟩
  · intro k
    have eq := ((S.mem.mp k).2).trans (S.mem.mp hx).2.symm
    exact G.across _ t.dart (congrArg axis (eq.symm.trans t.tip_entry))
  · intro k
    have eq := ((S.mem.mp k).2).trans (S.mem.mp hx).2.symm
    exact t.tip_diff (congrArg axis (t.last_entry.symm.trans eq))

end Switch

end Negami.Darts
