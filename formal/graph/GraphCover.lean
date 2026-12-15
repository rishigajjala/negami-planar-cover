import Graph
import KMapPeripheral

/-!
The passage from an ordinary graph cover to a labeled map.
In particular, the input does not stipulate any cyclic order of labels,
and we obtain finite permutations of neighbors from the graph axioms.
-/
namespace Negami

open Darts List Weights

theorem neighbor_labels (a b : KVertex) : b ∈ kNeighbors a ↔ K1222.adj a b := by
  change b ∈ kNeighbors a ↔ part a ≠ part b
  cases a with
  | none =>
    cases b with
    | none => decide
    | some i => exact (by decide :
        ∀ i : Words.Letter, some i ∈ kNeighbors none ↔ part none ≠ part (some i)) i
  | some i =>
    cases b with
    | none => exact (by decide :
        ∀ a : Words.Letter, none ∈ kNeighbors (some a) ↔ part (some a) ≠ part none) i
    | some j =>
      simpa [kNeighbors,part,Words.axis] using oct_adj i j

namespace Graph

variable {V : Type} {G : Graph V} {π : V → KVertex}

theorem IsCover.has_edge (h : G.IsCover K1222 π) : Nonempty G.Dart := by
  obtain ⟨x,hx⟩ := h.onto none
  have adj : K1222.adj (π x) (some 0) := by
    rw [hx]; exact (by decide : part none ≠ part (some 0))
  obtain ⟨y,e,_⟩ := h.lift x (some 0) adj
  exact ⟨⟨(x,y),e⟩⟩

namespace Rotation

variable (R : G.Rotation)

theorem pairs :
    ∃ L : List (G.Dart × G.Dart), L.flatMap ends ~ R.darts ∧
      ∀ e ∈ L, G.flip e.1 = e.2 ∧ G.flip e.2 = e.1 := by
  obtain ⟨a,h⟩ := R.flip_perm.cycles R.once
  have size : ∀ v ∈ a, v.length = 2 := by
    intro v hv
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ (h.cycle v hv).nonempty
    have pair : Cycle G.flip [x,G.flip x] := ⟨by simp, x, .cons (.cons (.nil _))⟩
    have nd : [x,G.flip x].Nodup := by simp [Ne.symm (G.flip_ne x)]
    exact (cycle_perm (h.cycle v hv) pair (h.part hv) nd hx mem_cons_self).length_eq
  obtain ⟨L,eq,both⟩ := cycle_pairs h size
  exact ⟨L, by rw [flatMap_def,eq]; exact h.cover, both⟩

theorem membership {v : List G.Dart} {x : G.Dart} (hv : v ∈ R.nodes) (hx : x ∈ v)
    (y : G.Dart) : y ∈ v ↔ x.val.1 = y.val.1 :=
  (R.node_cycles.class_iff hv hx).symm.trans (R.cyclic x y)

theorem bijection (h : G.IsCover K1222 π) {v : List G.Dart} (hv : v ∈ R.nodes)
    {x : G.Dart} (hx : x ∈ v) :
    v.map (fun y => π y.val.2) ~ kNeighbors (π x.val.1) := by
  have adj : ∀ y ∈ v, G.adj x.val.1 y.val.2 := by
    intro y hy
    rw [(R.membership hv hx y).mp hy]
    exact y.property
  have nd : (v.map (fun y => π y.val.2)).Nodup := by
    apply Darts.nodup_map (R.node_cycles.part hv)
    intro y hy z hz eq
    apply Subtype.ext
    exact Prod.ext (((R.membership hv hx y).mp hy).symm.trans ((R.membership hv hx z).mp hz))
      (h.unique _ _ _ (adj y hy) (adj z hz) eq)
  have fwd : v.map (fun y => π y.val.2) ⊆ kNeighbors (π x.val.1) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    exact (neighbor_labels _ _).mpr (h.maps _ _ (adj y hy))
  have rev : kNeighbors (π x.val.1) ⊆ v.map (fun y => π y.val.2) := by
    intro b hb
    obtain ⟨w,e,t⟩ := h.lift _ _ ((neighbor_labels _ _).mp hb)
    let y : G.Dart := ⟨(x.val.1,w),e⟩
    exact mem_map.mpr ⟨y,(R.membership hv hx y).mpr rfl,t⟩
  exact perm_of_size nd fwd (Nat.le_antisymm (nd.length_le_of_subset fwd)
    ((k_distinct _).length_le_of_subset rev))

/-- More generally, *any* rotation with positive total Euler characteristic
would give the input to the obstruction proof. -/
theorem to_map (h : G.IsCover K1222 π) (pos : R.edgeCount < R.vertexCount + R.faceCount) :
    Nonempty (KMap G.Dart) := by
  obtain ⟨L,linkPerm,paired⟩ := R.pairs
  obtain ⟨x⟩ := h.has_edge
  obtain ⟨_,hu,_⟩ := R.face_cycles.locate (R.all x)
  obtain ⟨out,inside,he⟩ : ∃ u us, R.faces = u :: us := by
    cases he : R.faces with
    | nil => rw [he] at hu; exact False.elim (not_mem_nil hu)
    | cons u us => exact ⟨u,us,rfl⟩
  let M : Incidence G.Dart :=
    { rot := R.rot, mate := G.flip, nodes := R.nodes, links := L
      outer := out, bounded := inside, once := linkPerm.symm.nodup R.once
      covers := fun a => linkPerm.symm.subset (R.all a)
      paired := paired
      atNodes := R.node_cycles.cover.trans linkPerm.symm
      atFaces := by rw [← he]; exact R.face_cycles.cover.trans linkPerm.symm
      rotations := R.node_cycles.cycle
      boundaries := by rw [← he]; exact R.face_cycles.cycle }
  refine ⟨⟨M, fun y => π y.val.1, ?_, ?_, ?_⟩⟩
  · exact fun y => congrArg π ((R.cyclic y (R.rot y)).mp (.step .refl)).symm
  · exact fun _ hv _ hy => R.bijection h hv hy
  · have edge : R.edgeCount = M.links.length := by
      have count : R.darts.length = M.links.length * 2 :=
        linkPerm.length_eq.symm.trans M.count_ports
      unfold edgeCount
      omega
    rw [edge,vertexCount,faceCount,he] at pos
    exact pos

theorem peripheral (h : G.IsCover K1222 π) (pos : R.edgeCount < R.vertexCount + R.faceCount) :
    ∃ E : Type, Nonempty (Peripheral E) := by
  obtain ⟨k⟩ := R.to_map h pos
  exact k.peripheral

end Rotation

theorem Planar.positive (h : G.IsCover K1222 π) (sphere : G.Planar) :
    ∃ R : G.Rotation, R.edgeCount < R.vertexCount + R.faceCount := by
  obtain ⟨R,cs,rep,euler⟩ := sphere
  obtain ⟨x⟩ := h.has_edge
  obtain ⟨y,hy,_⟩ := rep.2 x
  have present : 0 < cs.length := length_pos_of_mem hy
  exact ⟨R,by omega⟩

end Graph
end Negami

#print axioms Negami.Graph.Rotation.peripheral
#print axioms Negami.Graph.Planar.positive
