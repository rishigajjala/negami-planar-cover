import SplitRotation

/-!
Every face meets an old vertex and follows the original edges in
the same cyclic order after the degree-two vertex is suppressed.
Thus one subdivision step preserves the face count and adds one to
both the vertex and edge counts. This works for disconnected graphs,
bridges and repeated vertices on a face.
-/

namespace Negami.Graph

open List Darts

variable {V W : Type} {G : Graph V} {H : Graph W}

namespace SplitEdge

variable (S : G.SplitEdge H) (R : H.Rotation)

noncomputable def jump (a : H.Dart) := S.lift (G.flip (S.drop (R.rot a)))

theorem face_meets {u : List H.Dart} (m : u ∈ R.faces) : ∃ a ∈ u, S.Old a := by
  have c := R.face_cycles.cycle _ m
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ c.nonempty
  by_cases old : S.Old a
  · exact ⟨a,ha,old⟩
  exact ⟨R.face a,cycle_closed c ha,S.old_flip (fun h => old ((S.old_rot R _).mp h))⟩

theorem first (a : H.Dart) (k : S.Old a) : First R.face S.Old a (S.jump R a) := by
  let d := S.drop (R.rot a)
  have u : S.lift d = R.rot a := S.lift_drop ((S.old_rot R _).mpr k)
  have step : R.face a = S.back d := congrArg H.flip u.symm
  change First R.face S.Old a (S.lift (G.flip d))
  by_cases c : S.Cut d
  · have twice : R.face (R.face a) = S.lift (G.flip d) := by
      rw [step]
      change H.flip (R.rot (S.back d)) = _
      rw [S.swap R c]
      rfl
    rw [← twice]
    exact First.skip_one (by rw [step];exact S.back_new c) (by rw [twice];exact S.old_lift _)
  · have direct : R.face a = S.lift (G.flip d) := by rw [S.lift_flip c,u];rfl
    rw [← direct]
    exact First.now (by rw [direct];exact S.old_lift _)

theorem face_drop {a : H.Dart} (k : S.Old a) :
    S.drop (S.jump R a) = (S.suppressRotation R).face (S.drop a) := by
  rw [jump,S.drop_lift,S.drop_rot R k]
  rfl

theorem face_count : R.faceCount = (S.suppressRotation R).faceCount := by
  have h := R.face_cycles.retained (q := S.jump R)
    (fun _ m => S.face_meets R m) (fun d _ => S.first R d)
  have t := h.rename (g := (S.suppressRotation R).face) (S.once R)
    (fun _ m => S.face_drop R (mem_select.mp m).2)
  have e := t.length_eq (S.suppressRotation R).face_cycles
  rw [length_map,length_map] at e
  exact e

end SplitEdge

namespace Subdivision

/-- Suppression preserves the vertex-plus-face-minus-edge count
exactly. Isolated vertices are omitted by the rotation convention. -/
theorem counts (s : G.Subdivision H) (R : H.Rotation) :
    ∃ T : G.Rotation, ∃ n : Nat, R.edgeCount = T.edgeCount + n ∧
      R.vertexCount = T.vertexCount + n ∧ R.faceCount = T.faceCount := by
  induction s with
  | refl => exact ⟨R,0,rfl,rfl,rfl⟩
  | step _ a ih =>
    obtain ⟨T,n,e,v,f⟩ := ih (a.suppressRotation R)
    exact ⟨T,n+1,by rw [a.edge_count R,e,Nat.add_assoc],
      by rw [a.vertex_count R,v,Nat.add_assoc],(a.face_count R).trans f⟩

/-- A positive Euler surplus on a subdivision descends to the graph. -/
theorem suppress (s : G.Subdivision H) (R : H.Rotation)
    (h : R.edgeCount < R.vertexCount + R.faceCount) :
    ∃ T : G.Rotation, T.edgeCount < T.vertexCount + T.faceCount := by
  obtain ⟨T,n,e,v,f⟩ := s.counts R
  exact ⟨T,by omega⟩

end Subdivision

end Negami.Graph
