import DartIsland

/-! Give the component its own dart type and the incidence format used
by the degree-three and degree-four map construction. -/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {M : Matching R} {p : D → D}
    {a b d : List D} {A B : List (List D)} {x : D}

theorem cycle_pairs (h : Cycles p d A) (size : ∀ a ∈ A, a.length = 2) :
    ∃ L : List (D × D), L.map ends = A ∧
      ∀ e ∈ L, p e.1 = e.2 ∧ p e.2 = e.1 := by
  induction A generalizing d with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a A ih =>
    obtain ⟨L,rfl,paired⟩ := ih h.tail (fun _ ha => size _ (mem_cons_of_mem _ ha))
    have sz := size a mem_cons_self
    match a with
    | [] | [_] | _ :: _ :: _ :: _ => simp at sz
    | [x,y] =>
      have path := cycle_rebase (u := []) (x := x) (v := [y]) (h.cycle _ mem_cons_self)
      have e := chain_cons_iff.mp (show Chain p x [x,y] x from path)
      simp only [map_cons,map_nil,cons.injEq,cons_append,nil_append,and_true] at e
      refine ⟨(x,y)::L,rfl,?_⟩
      intro f hf
      rcases mem_cons.mp hf with rfl | hf
      · exact e
      · exact paired _ hf

namespace Core

variable (C : Core M)

abbrev Port := { x : D // x ∈ C.carrier }

noncomputable def origin : C.Port :=
  let ne := (C.faces.cycle _ mem_cons_self).nonempty
  let h := List.exists_mem_of_ne_nil _ ne
  ⟨Classical.choose h, C.faces.sub mem_cons_self (Classical.choose_spec h)⟩

noncomputable def enter (x : D) : C.Port :=
  if h : x ∈ C.carrier then ⟨x,h⟩ else C.origin

theorem enter_val (hx : x ∈ C.carrier) : (C.enter x).val = x := by
  unfold enter
  rw [dite_eq_left hx]

theorem enter_id (x : C.Port) : C.enter x.val = x :=
  Subtype.ext (C.enter_val x.property)

noncomputable def rot (x : C.Port) := C.enter (R.rot x.val)
noncomputable def mate (x : C.Port) := C.enter (M.mate x.val)
def label (x : C.Port) := R.label x.val
def mark (x : C.Port) := R.mark x.val

theorem rot_val (x : C.Port) : (C.rot x).val = R.rot x.val :=
  C.enter_val (C.vertices.on.closed x.property)

theorem mate_val (x : C.Port) : (C.mate x).val = M.mate x.val :=
  C.enter_val (C.pairs.on.closed x.property)

theorem nd : (C.carrier.map C.enter).Nodup := nodup_map C.pairs.nodup (by
  intro x hx y hy e
  rw [← C.enter_val hx,← C.enter_val hy,e])

theorem complete (x : C.Port) : x ∈ C.carrier.map C.enter :=
  mem_map.mpr ⟨x.val,x.property,C.enter_id _⟩

theorem local_nodes :
    Cycles C.rot (C.carrier.map C.enter) (C.nodes.map (List.map C.enter)) :=
  C.vertices.rename C.nd (fun _ hx => by simp [rot,C.enter_val hx])

theorem local_faces :
    Cycles (C.mate ∘ C.rot) (C.carrier.map C.enter)
      ((C.outer :: C.bounded).map (List.map C.enter)) :=
  C.faces.rename C.nd (fun _ hx => by
    simp only [Function.comp_apply,mate,C.rot_val,C.enter_val hx,Matching.plain])

theorem local_pairs :
    ∃ L : List (C.Port × C.Port), L.length = C.edges.length ∧
      L.flatMap ends ~ C.carrier.map C.enter ∧
      ∀ e ∈ L, C.mate e.1 = e.2 ∧ C.mate e.2 = e.1 := by
  have k := C.pairs.rename (g := C.mate) C.nd (fun _ hx => by simp [mate,C.enter_val hx])
  have sz : ∀ a ∈ C.edges.map (List.map C.enter), a.length = 2 := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    rw [length_map]
    exact M.pair_size C.pairs C.sub hv
  obtain ⟨L,eq,paired⟩ := cycle_pairs k sz
  refine ⟨L,?_,?_,paired⟩
  · simpa only [length_map] using congrArg List.length eq
  · rw [flatMap_def,eq]
    exact k.cover

noncomputable def links := Classical.choose C.local_pairs

theorem link_count : C.links.length = C.edges.length :=
  (Classical.choose_spec C.local_pairs).1

theorem link_perm : C.links.flatMap ends ~ C.carrier.map C.enter :=
  (Classical.choose_spec C.local_pairs).2.1

noncomputable def incidence : Incidence C.Port where
  rot := C.rot
  mate := C.mate
  nodes := C.nodes.map (List.map C.enter)
  links := C.links
  outer := C.outer.map C.enter
  bounded := C.bounded.map (List.map C.enter)
  once := C.link_perm.symm.nodup C.nd
  covers := fun x => C.link_perm.symm.subset (C.complete x)
  paired := (Classical.choose_spec C.local_pairs).2.2
  atNodes := C.local_nodes.cover.trans C.link_perm.symm
  atFaces := C.local_faces.cover.trans C.link_perm.symm
  rotations := C.local_nodes.cycle
  boundaries := C.local_faces.cycle

theorem euler : C.incidence.Euler := by
  unfold Incidence.Euler Incidence.faces
  change (C.nodes.map (List.map C.enter)).length +
    ((C.outer :: C.bounded).map (List.map C.enter)).length = C.links.length + 2
  rw [length_map,length_map,C.link_count]
  exact C.sphere

theorem plain_letters (s : a ⊆ C.carrier) :
    (a.map C.enter).map C.label = a.map R.label := by
  rw [map_map]
  exact map_congr_left (by intro x hx; simp [label,C.enter_val (s hx)])

theorem marked (s : a ⊆ C.carrier) :
    (a.map C.enter).filter C.mark = (a.filter R.mark).map C.enter := by
  rw [filter_map]
  exact congrArg (List.map C.enter)
    (filter_congr (by intro x hx; simp [mark,C.enter_val (s hx)]))

theorem lit_letters (s : a ⊆ C.carrier) :
    ((a.map C.enter).filter C.mark).map C.label = R.letters a := by
  rw [C.marked s]
  exact C.plain_letters (fun _ hx => s (mem_filter.mp hx).1)

theorem ray_letters (s : a ⊆ C.carrier) :
    (a.map C.enter).map (C.label ∘ C.mate) = a.map (R.label ∘ M.mate) := by
  rw [map_map]
  exact map_congr_left (by intro x hx; simp [label,C.mate_val,C.enter_val (s hx)])

end Core

end Negami.Darts
