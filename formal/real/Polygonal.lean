import Height
import SectionSweep
import SweepPositive
import Suppression

/-!
Connect straight and polygonal drawings in the Cartesian plane to
positive Euler characteristic, without invoking a drawing theorem.
-/
namespace Negami.Plane

variable {V W : Type} {G : Graph V} {H : Graph W} {p : V → Point}

theorem Straight.sweep [Finite V] (h : Straight G p) : G.SweepPlanar := by
  obtain ⟨vs,_,all⟩ := Finite.exists_univ_list V
  obtain ⟨S⟩ := h.section_drawing vs all
  exact S.sweep

theorem Straight.positive [Finite V] (h : Straight G p) (a : G.Dart) :
    ∃ R : G.Rotation, R.edgeCount < R.vertexCount + R.faceCount :=
  h.sweep.positive a

theorem subdivision_edge (s : G.Subdivision H) (a : G.Dart) : Nonempty H.Dart := by
  induction s with
  | refl => exact ⟨a⟩
  | step _ e _ => exact ⟨⟨(e.point,e.embed e.edge.val.1),(e.new_adj _).mpr (.inl rfl)⟩⟩

def Polygonal (G : Graph V) : Prop :=
  ∃ (W : Type) (H : Graph W) (q : W → Point), Finite W ∧ G.Subdivision H ∧ Straight H q

theorem Polygonal.positive (h : Polygonal G) (a : G.Dart) :
    ∃ R : G.Rotation, R.edgeCount < R.vertexCount + R.faceCount := by
  obtain ⟨_,_,_,finite,s,straight⟩ := h
  obtain ⟨e⟩ := subdivision_edge s a
  obtain ⟨R,pos⟩ := straight.positive e
  exact s.suppress R pos

#print axioms Polygonal.positive

end Negami.Plane
