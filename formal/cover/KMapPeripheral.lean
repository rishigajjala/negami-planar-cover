import KMapLayout
import DartIncidence
import DartWindow

/-!
From an arbitrary finite spherical cover to the selected peripheral
component. The result supplies exactly the interface consumed by the
contraction and boundary-word arguments.
-/

namespace Negami

open List Weights Words Darts Classical

variable {D : Type} {R : Darts.Layout D} {G : Drawing R}

namespace Darts.Core

noncomputable def peripheral (C : Core G.toMatching) (best : G.Best) :
    Peripheral C.Port where
  M := C.incidence
  label := C.label
  mark := C.mark
  euler := C.euler
  degree := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    rw [length_map]
    exact R.degree _ (C.nodes_sub ha)
  same := by
    intro x
    change C.label (C.rot x) = C.label x
    simp only [label,C.rot_val,R.same _ (C.sub x.property)]
  axis_ne := by
    intro x
    change axis (C.label x) ≠ axis (C.label (C.mate x))
    simp only [label,C.mate_val]
    exact G.across _ (C.sub x.property)
  distinct := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    change ((a.map C.enter).map (C.label ∘ C.mate)).Nodup
    rw [C.ray_letters (C.vertices.sub ha)]
    exact G.distinct _ (C.nodes_sub ha)
  one := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    rw [C.marked (C.vertices.sub ha),length_map]
    exact R.one _ (C.nodes_sub ha)
  size := by
    intro u hu
    change u ∈ (C.outer :: C.bounded).map (List.map C.enter) at hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    rw [length_map]
    exact G.toMatching.plain_size (C.faces.cycle _ ha)
      (fun _ h => C.sub (C.faces.sub ha h))
  outside := by
    intro i
    change i ∈ ((C.outer.map C.enter).filter C.mark).map C.label
    rw [C.lit_letters (C.faces.sub mem_cons_self)]
    exact C.outside i
  partition := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    have m := mem_cons_of_mem C.outer ha
    rw [C.lit_letters (C.faces.sub m)]
    exact R.partition (C.tame a ha) (fun _ h => C.sub (C.faces.sub m h)) (C.faces.part m)
  window := by
    intro u hu empty long
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    have m := mem_cons_of_mem C.outer ha
    rw [C.marked (C.faces.sub m),map_eq_nil_iff] at empty
    rw [length_map] at long
    rw [C.plain_letters (C.faces.sub m)]
    exact Drawing.window best (C.faces.part m) (fun _ h => C.sub (C.faces.sub m h))
      (C.faces.cycle _ m) empty long

end Darts.Core

/-- The input has ordinary neighborhood bijections and positive total Euler
characteristic. The output is a spherical peripheral map, with no topological,
extremal, or face-order hypotheses left to discharge. -/
theorem KMap.peripheral (G : KMap D) : ∃ E : Type, Nonempty (Peripheral E) := by
  obtain ⟨H,best⟩ := G.drawing.maximize
  obtain ⟨C⟩ := H.core
  exact ⟨C.Port,⟨C.peripheral best⟩⟩

end Negami
