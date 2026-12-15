import DartBalance

/-!
Select an actual component and an exterior face. A face without
marks is always tame, so an exceptional face, if present, has a mark.
Otherwise any marked face can serve as exterior.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {M : Matching R} {G : Drawing R}
    {a b d : List D} {A B C : List (List D)} {x y : D}

theorem Matching.pair_size (M : Matching R) (h : Cycles M.mate d A)
    (s : d ⊆ R.darts) (ha : a ∈ A) : a.length = 2 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (h.cycle _ ha).nonempty
  have m := s (h.sub ha hx)
  have pair : Cycle M.mate [x,M.mate x] :=
    ⟨by simp,x,by
      apply Chain.cons
      apply Chain.cons
      rw [M.reverse x m]
      exact .nil _⟩
  have nd : [x,M.mate x].Nodup := by simp [Ne.symm (M.mate_ne m)]
  exact (cycle_perm (h.cycle _ ha) pair (h.part ha) nd hx mem_cons_self).length_eq

theorem Matching.pair_count (M : Matching R) (h : Cycles M.mate d A)
    (s : d ⊆ R.darts) : d.length = 2*A.length := by
  have aux (T : List (List D)) (sub : T ⊆ A) : T.flatten.length = 2*T.length := by
    induction T with
    | nil => simp
    | cons a T ih =>
      rw [flatten_cons,length_append,M.pair_size h s (sub mem_cons_self),
        ih (fun _ ht => sub (mem_cons_of_mem _ ht)),length_cons]
      omega
  rw [← h.cover.length_eq]
  exact aux A (Subset.refl _)

theorem exterior (hq : Cycles R.rot d B) (sub : B ⊆ R.nodes)
    (hf : Cycles M.plain d C) (s : d ⊆ R.darts)
    (ne : d ≠ []) (few : defects R.apex C ≤ 1) :
    ∃ a T, C ~ a :: T ∧ a.filter R.mark ≠ [] ∧ ∀ b ∈ T, Tame R.apex b := by
  by_cases e : defects R.apex C = 0
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨v,hv,_⟩ := hq.locate hx
    have pos : v.filter R.mark ≠ [] := by
      have h := R.one _ (sub hv)
      exact fun t => by rw [t] at h; contradiction
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ pos
    obtain ⟨my,lit⟩ := mem_filter.mp hy
    obtain ⟨a,ha,ya⟩ := hf.locate (hq.sub hv my)
    obtain ⟨T,p,_⟩ := hf.front ha
    have mk : y ∈ a.filter R.mark := mem_filter.mpr ⟨ya,lit⟩
    refine ⟨_,_,p,by intro t; simp [t] at mk,?_⟩
    exact fun _ hb => (defects_zero _ _).mp e _ (p.symm.subset (mem_cons_of_mem _ hb))
  · rw [defects_zero] at e
    simp only [not_forall,exists_prop] at e
    obtain ⟨a,ha,bad⟩ := e
    obtain ⟨T,p,_⟩ := hf.front ha
    have mk : a.filter R.mark ≠ [] := fun empty => bad
      (R.singleton_tame (hf.part ha) (fun _ h => s (hf.sub ha h)) empty)
    rw [defects_perm R.apex p,defects_cons,ite_eq_right bad] at few
    exact ⟨_,_,p,mk,(defects_zero _ _).mp (by omega)⟩

/-- The selected component before restricting the dart type to its
carrier. All incidence and label statements still concern the old
darts. -/
structure Core (M : Matching R) where
  carrier : List D
  sub : carrier ⊆ R.darts
  edges : List (List D)
  nodes : List (List D)
  outer : List D
  bounded : List (List D)
  nodes_sub : nodes ⊆ R.nodes
  pairs : Cycles M.mate carrier edges
  vertices : Cycles R.rot carrier nodes
  faces : Cycles M.plain carrier (outer :: bounded)
  sphere : nodes.length + (outer :: bounded).length = edges.length + 2
  outside : ∀ i : Letter, i ∈ R.letters outer
  tame : ∀ b ∈ bounded, Tame R.apex b

theorem Drawing.core (G : Drawing R) : Nonempty (Core G.toMatching) := by
  obtain ⟨A,hA⟩ := G.toMatching.perm.cycles R.vertices.nodup
  obtain ⟨C,hC⟩ := G.toMatching.plain_on.cycles R.vertices.nodup
  have e := G.toMatching.pair_count hA (Subset.refl _)
  have en := G.positive
  obtain ⟨I⟩ := select_island hA R.vertices hC R.stars G.traced (by omega)
  obtain ⟨a,T,p,mk,ta⟩ := exterior I.right I.second_sub I.both I.sub I.connected.ne I.few
  have faces := I.both.reorder p
  have bal := G.toMatching.balanced I.left I.right I.sub I.second_sub
  have ext := R.leftover faces I.sub ta bal mk
  have nd := I.sphere
  have n := G.toMatching.pair_count I.left I.sub
  rw [p.length_eq] at nd
  exact ⟨⟨_,I.sub,_,_,a,T,I.second_sub,I.left,I.right,faces,by omega,ext,ta⟩⟩

end Negami.Darts
