import SplitVertex

/-!
Transport the old vertex cycles from the subdivided graph, retaining
every old vertex with incident edges and dropping one degree-two cycle.
-/

namespace Negami.Graph.SplitEdge

open List Darts

variable {V W : Type} {G : Graph V} {H : Graph W} (S : G.SplitEdge H) (R : H.Rotation)

noncomputable def darts : List G.Dart := (select S.Old R.darts).map S.drop

theorem once : (S.darts R).Nodup :=
  nodup_map (R.once.sublist filter_sublist) (fun _ a _ b =>
    S.drop_inj (mem_select.mp a).2 (mem_select.mp b).2)

theorem complete (d : G.Dart) : d ∈ S.darts R :=
  mem_map.mpr ⟨S.lift d,mem_select.mpr ⟨R.all _,S.old_lift _⟩,S.drop_lift d⟩

noncomputable def rot (d : G.Dart) := S.drop (R.rot (S.lift d))

theorem lift_rot (d : G.Dart) : S.lift (S.rot R d) = R.rot (S.lift d) :=
  S.lift_drop ((S.old_rot R _).mpr (S.old_lift d))

theorem drop_rot {a : H.Dart} (k : S.Old a) : S.drop (R.rot a) = S.rot R (S.drop a) := by
  rw [rot,S.lift_drop k]

theorem rot_perm : On (S.rot R) (S.darts R) := by
  apply perm_of_size
  · apply nodup_map (S.once R)
    intro d _ e _ eq
    have t := congrArg S.lift eq
    rw [S.lift_rot,S.lift_rot] at t
    exact S.lift_inj (R.perm.inj R.once (R.all _) (R.all _) t)
  · exact fun _ _ => S.complete R _
  · exact length_map _

theorem lift_reach {d e : G.Dart} (r : Reach (S.rot R) d e) :
    Reach R.rot (S.lift d) (S.lift e) := by
  induction r with
  | refl => exact .refl
  | step _ ih => rw [S.lift_rot]; exact .step ih

theorem drop_reach {a b : H.Dart} (k : S.Old a) (r : Reach R.rot a b) :
    Reach (S.rot R) (S.drop a) (S.drop b) := by
  induction r with
  | refl => exact .refl
  | step p ih =>
    rw [S.drop_rot R (((S.stable R).reach R.perm.closed (R.all _) p).mp k)]
    exact .step ih

theorem cyclic (d e : G.Dart) : Reach (S.rot R) d e ↔ d.val.1 = e.val.1 := by
  constructor
  · exact fun r => S.inj _ _ ((R.cyclic _ _).mp (S.lift_reach R r))
  · intro eq
    have p : Reach R.rot (S.lift d) (S.lift e) :=
      (R.cyclic _ _).mpr (congrArg S.embed eq)
    simpa using S.drop_reach R (S.old_lift d) p

noncomputable def suppressRotation : G.Rotation :=
  ⟨S.darts R,S.once R,S.complete R,S.rot R,S.rot_perm R,S.cyclic R⟩

theorem edge_count : R.edgeCount = (S.suppressRotation R).edgeCount + 1 := by
  have size := (select_perm S.Old R.darts).length_eq
  have add := (S.extra_cycles R).cover.length_eq
  simp [extra] at add
  rw [length_append] at size
  change R.darts.length / 2 = (S.darts R).length / 2 + 1
  rw [darts,length_map]
  omega

theorem vertex_count : R.vertexCount = (S.suppressRotation R).vertexCount + 1 := by
  obtain ⟨u,v,p,hu,hv⟩ := R.node_cycles.halves (S.stable R)
  have extra := hv.length_eq (S.extra_cycles R)
  have keep := hu.rename (g := S.rot R) (S.once R)
    (fun _ m => S.drop_rot R (mem_select.mp m).2)
  have count := keep.length_eq (S.suppressRotation R).node_cycles
  rw [length_map] at count
  unfold Rotation.vertexCount
  rw [p.length_eq,length_append,count,extra]
  rfl

end Negami.Graph.SplitEdge
