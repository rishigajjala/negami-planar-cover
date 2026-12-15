import SectionTransfer

/-!
A drawing satisfying the vertex-section tests gives a combinatorial
sweep, including events with an empty incoming or outgoing interval.
-/

namespace Negami.Graph.SectionDrawing

open List

variable {V Y : Type} {G : Graph V}

theorem Future.run {S : G.SectionDrawing Y} {vs : List V} {ds : List G.Dart}
    (p : S.Future vs) (a : S.Active vs ds) : G.Sweep ds vs [] := by
  induction vs generalizing ds with
  | nil =>
    have empty : ds = [] := by
      apply eq_nil_iff_forall_not_mem.mpr
      exact fun d h => not_mem_nil ((a.mem d).mp h).2
    rw [empty]
    exact .nil _
  | cons x xs ih =>
    obtain ⟨left,ins,right,b⟩ := a.split
    obtain ⟨outs,o⟩ := S.get_out x xs
    rw [b.cut]
    exact .step (b.here p a o) (b.incident_nd p a o) (ih p.tail (b.change p a o))

/-- Sweeping from left to right replaces one contiguous interval
of active darts at each vertex. -/
theorem sweep (S : G.SectionDrawing Y) : G.SweepPlanar := by
  obtain ⟨vs,nd,all,p⟩ := S.order
  refine ⟨vs,nd,all,p.run ⟨by simp,?_,by simp⟩⟩
  intro d
  simp [all]

end Negami.Graph.SectionDrawing
