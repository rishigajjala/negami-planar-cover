import KMapDelete

/-!
Every peripheral site loses exactly one ray. It retains degree four
and exactly one marked sector. The Euler count becomes the positivity
condition of a drawing.
-/

namespace Negami.KMap

open List Weights Words Darts Classical

variable {D : Type} (G : KMap D) {u v : List D}

theorem one_spoke (hv : v ∈ G.sites) :
    ∃ s ∈ v, G.ray s = none ∧ ∀ x ∈ v, G.ray x = none → x = s := by
  obtain ⟨h, inside⟩ := mem_select.mp hv
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (G.per_cycles.cycle _ hv).nonempty
  have e := G.neighbors _ h x hx
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (inside x hx)
  rw [hi] at e
  obtain ⟨s,hs,eq⟩ := mem_map.mp (e.symm.subset (by simp [kNeighbors] : none ∈ kNeighbors (some i)))
  exact ⟨s,hs,eq,fun z hz q => map_inj (G.rays h) hz hs (q.trans eq.symm)⟩

theorem one_record (hv : v ∈ G.sites) :
    ∃ s ∈ select G.keep v, G.lit s = true ∧ ∀ x ∈ v, G.lit x = true → x = s := by
  obtain ⟨z,hz,t,one⟩ := G.one_spoke hv
  have h := G.per_cycles.cycle _ hv
  obtain ⟨s,hs,e⟩ := On.surj h.perm hz
  have k : G.ray (G.M.rot s) = none := by rw [e,t]
  have keep : G.keep s :=
    ⟨(mem_select.mp hv).2 s hs, fun r => G.ray_change _ (k.trans r.symm)⟩
  refine ⟨s,mem_select.mpr ⟨hs,keep⟩,(G.lit_iff _).mpr k,?_⟩
  intro x hx he
  exact G.vertices.on.inj G.M.once (G.all_darts _) (G.all_darts _)
    ((one _ (cycle_closed h hx) ((G.lit_iff x).mp he)).trans e.symm)

theorem retained_vertices : Cycles G.turn G.darts G.nodes := by
  rw [← G.per_select]
  apply G.per_cycles.retained
  · intro a ha
    obtain ⟨s,hs,_⟩ := G.one_record ha
    exact ⟨_,mem_select.mp hs⟩
  · exact fun _ _ hx => G.turn_first hx

theorem four (hu : u ∈ G.nodes) : u.length = 4 := by
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
  obtain ⟨s,hs,t,one⟩ := G.one_spoke hv
  obtain ⟨h,all⟩ := mem_select.mp hv
  have deg : v.length = 5 := by
    rw [G.degree h hs, ite_eq_right (all s hs)]
  have eq : select (fun x => ¬G.keep x) v ~ [s] := by
    apply (perm_ext_iff_of_nodup ((G.per_cycles.part hv).sublist filter_sublist) (by simp)).mpr
    intro x
    change x ∈ select (fun x => ¬G.keep x) v ↔ x ∈ [s]
    rw [mem_select,mem_singleton]
    constructor
    · rintro ⟨hx,neg⟩
      exact one _ hx (Classical.byContradiction (fun k => neg ⟨all _ hx,k⟩))
    · rintro rfl
      exact ⟨hs,fun k => k.2 t⟩
  have n := (select_perm G.keep v).length_eq
  rw [length_append,eq.length_eq] at n
  simp only [length_cons,length_nil] at n
  omega

theorem unique_mark (hu : u ∈ G.nodes) : (u.filter G.lit).length = 1 := by
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
  obtain ⟨s,hs,t,one⟩ := G.one_record hv
  have nd := (G.per_cycles.part hv).sublist (filter_sublist (p := fun x => decide (G.keep x)))
  have eq : (select G.keep v).filter G.lit ~ [s] := by
    apply (perm_ext_iff_of_nodup (nd.sublist filter_sublist) (by simp)).mpr
    intro x
    rw [mem_filter,mem_singleton]
    constructor
    · exact fun ⟨hx,k⟩ => one _ (mem_select.mp hx).1 k
    · rintro rfl
      exact ⟨hs,t⟩
  exact eq.length_eq

theorem distinct (hu : u ∈ G.nodes) : (u.map (G.shade ∘ G.M.mate)).Nodup := by
  have nd := G.retained_vertices.part hu
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
  apply nodup_map nd
  intro x hx y hy he
  obtain ⟨mx,kx⟩ := mem_select.mp hx
  obtain ⟨my,ky⟩ := mem_select.mp hy
  apply map_inj (G.rays (mem_select.mp hv).1) mx my
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp kx.2
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp ky.2
  change (G.ray x).getD 0 = (G.ray y).getD 0 at he
  rw [hi,hj] at he ⊢
  exact congrArg some he

noncomputable def layout : Layout D where
  darts := G.darts
  rot := G.turn
  apex := G.order
  mark := G.lit
  label := G.shade
  nodes := G.nodes
  groups := G.groups
  vertices := G.retained_vertices
  stars := G.star_cycles
  same := fun x _ => G.turn_same x
  degree := fun _ h => G.four h
  one := fun _ h => G.unique_mark h
  fixed := fun _ _ h => G.order_fixed h
  star := fun _ h => G.stars h

theorem retained_faces :
    Cycles ((G.M.mate ∘ G.turn) ∘ G.order) G.darts G.faces :=
  G.boundaries.retained (fun _ h => G.face_hits h) (fun _ _ h => G.face_return h)

theorem positive : 3*G.darts.length < 2*(G.nodes.length + G.groups.length + G.faces.length) := by
  have e := G.euler
  have p := G.M.count_ports
  have v := G.site_count
  have g := G.group_count
  have d := G.dart_count
  simp only [nodes, faces, length_map]
  omega

noncomputable def drawing : Drawing G.layout where
  mate := G.M.mate
  inside := fun _ h => G.mem_darts.mpr (G.keep_mate (G.mem_darts.mp h))
  reverse := fun _ _ => G.M.mate_mate _
  across := fun _ h => G.axis_ne (G.mem_darts.mp h)
  distinct := fun _ h => G.distinct h
  faces := G.faces
  traced := G.retained_faces
  positive := G.positive

end Negami.KMap
