import ArcMiddle

/-!
Pass to regions indexed by unordered endpoints. We take the union
of the two routes for each edge. Thus the two given parametrizations
of that edge need not be related.
-/

noncomputable section
namespace Negami.Plane

open Set
variable {V : Type} {G : Graph V} {p : V → Point} {A : ArcDrawing G p}

namespace Trimmed

variable (T : Trimmed A)

private def area (a b : V) : Set Point :=
  {x | ∃ d : G.Dart, Same a b d.val.1 d.val.2 ∧ x ∈ T.route d}

private theorem area_symm (a b : V) : T.area a b = T.area b a := by
  ext x
  have flip {a b : V} (h : x ∈ T.area a b) : x ∈ T.area b a := by
    obtain ⟨d, e, inside⟩ := h
    refine ⟨d, ?_, inside⟩
    rcases e with e | e
    · exact .inr ⟨e.2,e.1⟩
    · exact .inl ⟨e.2,e.1⟩
  exact ⟨flip,flip⟩

private theorem area_vertex (a b v : V) (h : p v ∈ T.area a b) :
    v = a ∨ v = b := by
  obtain ⟨d, e, inside⟩ := h
  have hit := T.route_vertex v inside
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hit
  · exact hit.symm

private theorem area_meet (a b c d : V) (x : Point) (h : x ∈ T.area a b)
    (k : x ∈ T.area c d) (nv : ∀ v, x ≠ p v) : Same a b c d := by
  obtain ⟨e, he, left⟩ := h
  obtain ⟨f, hf, right⟩ := k
  have same := T.route_meet left right nv
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases same with rfl | rfl <;> simp [Same, Graph.flip]

private def regions : Regions G p where
  inj := A.injective
  area := T.area
  symm := fun a b _ => T.area_symm a b
  start := fun a b h => ⟨⟨(a,b),h⟩, .inl ⟨rfl,rfl⟩, T.route_start ⟨(a,b),h⟩⟩
  incident := fun a b _ v => T.area_vertex a b v
  meet := fun a b c d _ _ => T.area_meet a b c d

private theorem joined [Finite V] : T.regions.joined := by
  intro a b h
  let d : G.Dart := ⟨(a,b),h⟩
  obtain ⟨n,w⟩ := T.route_travel d
  exact ⟨n,w.mono (fun _ hz => ⟨d,.inl ⟨rfl,rfl⟩,hz⟩)⟩

end Trimmed

/-- Every finite continuous drawing provides compatible regions
containing polygonal chains for all the edges. -/
theorem ArcDrawing.regions [Finite V] (A : ArcDrawing G p) :
    ∃ R : Regions G p, R.joined := by
  obtain ⟨T⟩ := A.trim
  exact ⟨T.regions,T.joined⟩

end Negami.Plane

#print axioms Negami.Plane.ArcDrawing.regions
