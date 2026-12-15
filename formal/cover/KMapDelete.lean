import KMap

/-! Delete apexes and spokes. Record the position of every spoke at
the preceding peripheral dart, and transport the rotation at an apex
to a permutation of its six recorded positions. -/

namespace Negami.KMap

open List Weights Words Darts Classical

variable {D : Type} (G : KMap D)

noncomputable def prev (x : D) : D :=
  Classical.choose (G.vertices.on.surj (G.all_darts x))

theorem prev_right (x : D) : G.M.rot (G.prev x) = x :=
  (Classical.choose_spec (G.vertices.on.surj (G.all_darts x))).2

theorem prev_left (x : D) : G.prev (G.M.rot x) = x :=
  G.vertices.on.inj G.M.once (G.all_darts _) (G.all_darts _) (G.prev_right _)

noncomputable def bridge (x : D) : D := G.prev (G.M.mate x)

noncomputable def order (x : D) : D :=
  if G.lit x then G.bridge (G.M.rot (G.face x)) else x

theorem bridge_rot (x : D) : G.M.rot (G.bridge x) = G.M.mate x := G.prev_right _

theorem bridge_label (x : D) : G.label (G.bridge x) = G.ray x := by
  rw [← G.same (G.bridge x), G.bridge_rot]
  rfl

theorem bridge_face (x : D) : G.bridge (G.face x) = x := by
  simp only [bridge, face, Function.comp_apply, G.M.mate_mate, G.prev_left]

theorem face_bridge (x : D) : G.face (G.bridge x) = x := by
  simp only [face, Function.comp_apply, G.bridge_rot, G.M.mate_mate]

theorem record {x : D} (h : ¬G.site x) :
    G.keep (G.bridge x) ∧ G.lit (G.bridge x) = true := by
  have e : G.label x = none := Classical.byContradiction h
  have s : G.ray (G.M.rot (G.bridge x)) = none := by
    rw [G.bridge_rot]
    simp only [ray,G.M.mate_mate,e]
  refine ⟨⟨?_, fun r => G.ray_change _ (s.trans r.symm)⟩, (G.lit_iff _).mpr s⟩
  unfold site
  rw [G.bridge_label]
  exact G.apex_leaf h

theorem order_bridge {x : D} (h : ¬G.site x) :
    G.order (G.bridge x) = G.bridge (G.M.rot x) := by
  simp [order, (G.record h).2, G.face_bridge]

theorem lit_apex {x : D} (h : G.lit x = true) : ¬G.site (G.face x) :=
  fun e => e ((G.lit_iff x).mp h)

theorem order_fixed {x : D} (h : G.lit x = false) : G.order x = x := by simp [order,h]

theorem face_return {x : D} (h : G.keep x) :
    First G.face G.keep x (((G.M.mate ∘ G.turn) ∘ G.order) x) := by
  cases e : G.lit x with
  | false =>
    have k : G.keep (G.M.rot x) := ⟨(G.next_site _).mpr h.1,(G.dark_iff x).mp e⟩
    have f := First.now (p := G.face) (P := G.keep) (x := x) (G.keep_mate k)
    simpa [G.order_fixed e,turn,e,face] using f
  | true =>
    have h₁ := G.lit_apex e
    obtain ⟨hs,hr⟩ := G.apex_next h₁
    have h₂ : ¬ G.keep (G.face (G.face x)) := fun k => k.2 hr
    have h₃ := G.face_spoke hs hr
    have next := First.skip_two (p := G.face) (P := G.keep) (x := x)
      (fun k => h₁ k.1) h₂ h₃
    have r : ¬ G.site (G.M.rot (G.face x)) := fun k => h₁ ((G.next_site _).mp k)
    have m := (G.record r).2
    simp only [Function.comp_apply, order, e, ite_true, turn, m, G.bridge_rot]
    exact next

noncomputable def per := select G.site G.M.ports
noncomputable def top := select (fun x => ¬ G.site x) G.M.ports
noncomputable def darts := select G.keep G.M.ports
noncomputable def litDarts := select (fun x => G.lit x = true) G.darts
noncomputable def darkDarts := select (fun x => ¬G.lit x = true) G.darts
noncomputable def sites := select (fun a => ∀ x ∈ a, G.site x) G.M.nodes
noncomputable def apexes := select (fun a => ∀ x ∈ a, ¬G.site x) G.M.nodes
noncomputable def nodes := G.sites.map (select G.keep)
noncomputable def faces := G.M.faces.map (select G.keep)
noncomputable def groups :=
  G.apexes.map (List.map G.bridge) ++ G.darkDarts.map (fun x => [x])

@[simp] theorem mem_per {x : D} : x ∈ G.per ↔ G.site x := by simp [per,G.all_darts]
@[simp] theorem mem_top {x : D} : x ∈ G.top ↔ ¬ G.site x := by simp [top,G.all_darts]
@[simp] theorem mem_darts {x : D} : x ∈ G.darts ↔ G.keep x := by simp [darts,G.all_darts]
@[simp] theorem mem_lit {x : D} :
    x ∈ G.litDarts ↔ G.keep x ∧ G.lit x = true := by simp [litDarts]
@[simp] theorem mem_dark {x : D} :
    x ∈ G.darkDarts ↔ G.keep x ∧ G.lit x = false := by simp [darkDarts]

theorem per_cycles : Cycles G.M.rot G.per G.sites := G.vertices.selected G.stable

theorem top_cycles : Cycles G.M.rot G.top G.apexes := G.vertices.selected G.stable.neg

theorem site_count : G.M.nodes.length = G.sites.length + G.apexes.length := by
  obtain ⟨u,v,perm,hu,hv⟩ := G.vertices.halves G.stable
  rw [perm.length_eq,length_append,hu.length_eq G.per_cycles,hv.length_eq G.top_cycles]

theorem per_select : select G.keep G.per = G.darts := by
  unfold per darts
  rw [select_select]
  exact select_congr (by intro x _; simp [keep])

theorem spokes_perm :
    G.top.map G.M.mate ~ select (fun x => ¬ G.keep x) G.per := by
  apply map_perm (g := G.M.mate) G.top_cycles.nodup
    (G.per_cycles.nodup.sublist filter_sublist)
  · intro x hx
    have n := G.mem_top.mp hx
    have r : G.site (G.M.mate x) := G.apex_leaf n
    have bad : ¬ G.keep (G.M.mate x) := by
      intro k
      have t := G.keep_mate k
      rw [G.M.mate_mate] at t
      exact n t.1
    exact ⟨mem_select.mpr ⟨G.mem_per.mpr r,bad⟩,G.M.mate_mate _⟩
  · intro x hx
    obtain ⟨t,n⟩ := mem_select.mp hx
    exact ⟨G.mem_top.mpr (fun h => n ⟨G.mem_per.mp t,h⟩),G.M.mate_mate _⟩

theorem dart_count : G.M.ports.length = G.darts.length + 2*G.top.length := by
  have eq : G.M.ports ~ G.per ++ G.top := select_perm _ _
  have eq' := select_perm G.keep G.per
  rw [G.per_select] at eq'
  have count := G.spokes_perm.length_eq
  rw [length_map] at count
  rw [eq.length_eq,length_append,eq'.length_eq,length_append,← count]
  omega

theorem records_perm : G.top.map G.bridge ~ G.litDarts := by
  apply map_perm (g := G.face) G.top_cycles.nodup
    ((G.vertices.nodup.sublist filter_sublist).sublist filter_sublist)
  · exact fun x hx => ⟨G.mem_lit.mpr (G.record (G.mem_top.mp hx)),G.face_bridge x⟩
  · exact fun x hx => ⟨G.mem_top.mpr (G.lit_apex (G.mem_lit.mp hx).2),G.bridge_face x⟩

theorem group_count : G.groups.length + G.top.length = G.apexes.length + G.darts.length := by
  have eq : G.darts ~ G.litDarts ++ G.darkDarts := select_perm _ _
  have count := G.records_perm.length_eq
  rw [length_map] at count
  rw [eq.length_eq,length_append,← count]
  simp only [groups,length_append,length_map]
  omega

theorem star_cycles : Cycles G.order G.darts G.groups := by
  have r := G.records_perm
  have nd : G.darts.Nodup := G.vertices.nodup.sublist filter_sublist
  have eq : G.darts ~ G.litDarts ++ G.darkDarts := select_perm _ _
  have n := eq.nodup nd
  have lit := G.top_cycles.rename (g := G.order)
    (r.symm.nodup (nodup_append.mp n).1)
    (fun _ hx => (G.order_bridge (G.mem_top.mp hx)).symm)
  have dark := (Cycles.of_id (nodup_append.mp n).2.1).congr (q := G.order)
    (fun _ hx => (G.order_fixed (G.mem_dark.mp hx).2).symm)
  exact ((lit.cast r).append dark n).cast eq.symm

theorem stars {a : List D} (ha : a ∈ G.groups) :
    ((∀ x ∈ a, G.lit x = true) ∧ Perfect (a.map G.shade)) ∨
    (∃ x, a = [x] ∧ G.lit x = false) := by
  rcases mem_append.mp ha with ha | ha
  · obtain ⟨v,hv,rfl⟩ := mem_map.mp ha
    have htop := (mem_select.mp hv).2
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (G.top_cycles.cycle _ hv).nonempty
    have e := G.neighbors v (mem_select.mp hv).1 x hx
    have n : G.label x = none := Classical.byContradiction (htop x hx)
    rw [n] at e
    have t := e.map (fun t => t.getD 0)
    have eq : (v.map G.bridge).map G.shade ~ alphabet := by
      simpa [map_map, Function.comp_def, shade, G.bridge_label, ray, kNeighbors] using t
    left
    constructor
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact (G.record (htop z hz)).2
    · exact (show Perfect alphabet from ⟨by decide, by decide⟩).perm eq.symm
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    exact .inr ⟨x,rfl,(G.mem_dark.mp hx).2⟩

end Negami.KMap
