import DartStars

/-!
Counting a fixed oriented edge type of the octahedron in two ways
shows that the marked labels of every peripheral component are
balanced. This includes the marks of a possibly exceptional face.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {a b d : List D} {A B : List (List D)}
    {x y : D} {i j : Letter}

theorem unique_count (h : a.Nodup) (hx : x ∈ a) (eq : ∀ y ∈ a, y = x) : a.length = 1 := by
  have e : a ~ [x] := (perm_ext_iff_of_nodup h (by simp)).mpr (by
    intro y
    rw [mem_singleton]
    exact ⟨eq y,fun h => h.symm ▸ hx⟩)
  exact e.length_eq

theorem through_axis : ∀ i j : Letter, ∃ k : Letter, axis i ≠ axis k ∧ axis j ≠ axis k := by
  decide

namespace Matching

variable (M : Matching R)

def route (i j : Letter) (x : D) := R.label x = i ∧ R.label (M.mate x) = j

theorem neighbors (ha : a ∈ R.nodes) (hx : x ∈ a) :
    a.map (R.label ∘ M.mate) ~ octNeighbors (R.label x) := by
  apply perm_of_size (M.distinct _ ha)
  · intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    rw [oct_adj]
    have ne := M.across _ (R.vertices.sub ha hy)
    rwa [R.same_vertex ha hx hy] at ne
  · rw [length_map, R.degree _ ha, oct_degree]

theorem route_one (ha : a ∈ R.nodes) (hx : x ∈ a) (e : R.label x = i)
    (adj : axis i ≠ axis j) : (select (M.route i j) a).length = 1 := by
  have p := M.neighbors ha hx
  rw [e] at p
  obtain ⟨z,hz,t⟩ := mem_map.mp (p.symm.subset ((oct_adj i j).mpr adj))
  have mz : z ∈ select (M.route i j) a :=
    mem_select.mpr ⟨hz,(R.same_vertex ha hx hz).trans e,t⟩
  apply unique_count ((R.vertices.part ha).sublist filter_sublist) mz
  intro y hy
  obtain ⟨my,_,u⟩ := mem_select.mp hy
  exact map_inj (M.distinct _ ha) my hz (u.trans t.symm)

theorem route_count (ha : a ∈ R.nodes) (adj : axis i ≠ axis j) :
    (R.letters a).count i = (select (M.route i j) a).length := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (R.vertices.cycle _ ha).nonempty
  by_cases e : R.label x = i
  · rw [M.route_one ha hx e adj]
    have one := R.one a ha
    have aux : ∀ y ∈ a.filter R.mark, R.label y = i := fun y hy =>
      (R.same_vertex ha hx (mem_filter.mp hy).1).trans e
    unfold Layout.letters
    generalize a.filter R.mark = v at one aux ⊢
    match v with
    | [] | _ :: _ :: _ => simp at one
    | [y] => simp [aux y (by simp)]
  · have t : select (M.route i j) a = [] := by
      apply eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨my,ey,_⟩ := mem_select.mp hy
      exact e ((R.same_vertex ha hx my).symm.trans ey)
    rw [t,length_nil,count_eq_zero]
    intro h
    obtain ⟨y,hy,ey⟩ := mem_map.mp h
    exact e ((R.same_vertex ha hx (mem_filter.mp hy).1).symm.trans ey)

theorem route_total (hq : Cycles R.rot d B) (sub : B ⊆ R.nodes) (adj : axis i ≠ axis j) :
    (R.letters d).count i = (select (M.route i j) d).length := by
  have aux (T : List (List D)) (s : T ⊆ R.nodes) :
      (R.letters T.flatten).count i = (select (M.route i j) T.flatten).length := by
    induction T with
    | nil => simp [Layout.letters,select]
    | cons a T ih =>
      have h := M.route_count (s mem_cons_self) adj
      have t := ih (fun _ hx => s (mem_cons_of_mem _ hx))
      rw [flatten_cons,select_append,length_append,← h,← t]
      simp only [Layout.letters,filter_append,map_append,count_append]
  have l := ((hq.cover.filter R.mark).map R.label).count_eq i
  have r : select (M.route i j) B.flatten ~ select (M.route i j) d := hq.cover.filter _
  exact l.symm.trans ((aux B sub).trans r.length_eq)

theorem reverse_route (hp : Cycles M.mate d A) (s : d ⊆ R.darts) :
    (select (M.route i j) d).map M.mate ~ select (M.route j i) d := by
  apply map_perm (g := M.mate) (hp.nodup.sublist filter_sublist) (hp.nodup.sublist filter_sublist)
  · intro x hx
    obtain ⟨mx,e,t⟩ := mem_select.mp hx
    have eq := M.reverse _ (s mx)
    exact ⟨mem_select.mpr ⟨hp.on.closed mx,t,by rw [eq,e]⟩,eq⟩
  · intro x hx
    obtain ⟨mx,e,t⟩ := mem_select.mp hx
    have eq := M.reverse _ (s mx)
    exact ⟨mem_select.mpr ⟨hp.on.closed mx,t,by rw [eq,e]⟩,eq⟩

theorem balanced (hp : Cycles M.mate d A) (hq : Cycles R.rot d B)
    (s : d ⊆ R.darts) (sub : B ⊆ R.nodes) : Balanced (R.letters d) := by
  have eq (i j : Letter) (adj : axis i ≠ axis j) :
      (R.letters d).count i = (R.letters d).count j := by
    rw [M.route_total hq sub adj,M.route_total hq sub adj.symm]
    have e := (M.reverse_route (i := i) (j := j) hp s).length_eq
    rwa [length_map] at e
  refine ⟨(R.letters d).count 0, fun i => ?_⟩
  obtain ⟨j,e,t⟩ := through_axis i 0
  exact (eq _ _ e).trans (eq _ _ t).symm

end Matching

namespace Layout

variable (R : Layout D)

theorem balanced_parts {p : D → D} (h : Cycles p d A) (s : d ⊆ R.darts)
    (ta : ∀ a ∈ A, Tame R.apex a) : Balanced (R.letters A.flatten) := by
  suffices aux : ∀ B : List (List D), B ⊆ A → Balanced (R.letters B.flatten) from
    aux A (Subset.refl _)
  intro B
  induction B with
  | nil => exact fun _ => ⟨0,by simp [letters]⟩
  | cons a B ih =>
    intro sub
    have ma := sub mem_cons_self
    have sa : a ⊆ R.darts := fun _ hx => s (h.sub ma hx)
    obtain ⟨u,hu⟩ := (R.tame_stars (ta _ ma) sa (h.part ma)).balanced
    obtain ⟨v,hv⟩ := ih (fun _ hx => sub (mem_cons_of_mem _ hx))
    refine ⟨u+v,fun i => ?_⟩
    rw [flatten_cons]
    unfold letters at *
    rw [filter_append,map_append,count_append,hu,hv]

theorem leftover {p : D → D} (h : Cycles p d (a :: A)) (s : d ⊆ R.darts)
    (ta : ∀ b ∈ A, Tame R.apex b) (bal : Balanced (R.letters d))
    (some_mark : a.filter R.mark ≠ []) : ∀ i : Letter, i ∈ R.letters a := by
  have sub : A.flatten ⊆ R.darts := fun _ hx => s (h.cover.subset (mem_append_right a hx))
  obtain ⟨q,hq⟩ := R.balanced_parts h.tail sub ta
  obtain ⟨r,hr⟩ := bal
  have count (i : Letter) : (R.letters a).count i + q = r := by
    have e := ((h.cover.filter R.mark).map R.label).count_eq i
    rw [flatten_cons,filter_append,map_append,count_append] at e
    unfold letters at *
    rw [hq,hr] at e
    exact e
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ some_mark
  have pos : 0 < (R.letters a).count (R.label x) := count_pos_iff.mpr (mem_map_of_mem hx)
  intro i
  have := count (R.label x)
  have := count i
  exact count_pos_iff.mp (by omega)

end Layout

end Negami.Darts
