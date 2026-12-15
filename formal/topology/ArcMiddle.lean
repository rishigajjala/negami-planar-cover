import ArcSpokes

/-!
An open neighborhood of each compact middle piece is obtained by
strict distance comparisons with all other edges, avoiding their
radial segments and all vertices. A path for one dart lies in the
union of its neighborhood and its own radial segments.
-/

noncomputable section
namespace Negami.Plane.Trimmed

open Set Metric

variable {V : Type} {G : Graph V} {p : V → Point} {A : ArcDrawing G p}
    (T : Trimmed A) {a b : G.Dart} {x : Point}

private def tube (a : G.Dart) : Set Point :=
  (Set.range p)ᶜ ∩
  ⋂ b : {d : G.Dart // ¬ (a = d ∨ a = G.flip d)},
    (T.spokes b.val)ᶜ ∩ {z | infDist z (T.mid a) < infDist z (T.mid b.val)}

private theorem tube_open [Finite V] (a : G.Dart) : IsOpen (T.tube a) := by
  apply IsOpen.inter
  · exact (Set.finite_range p).isClosed.isOpen_compl
  · apply isOpen_iInter_of_finite
    intro b
    exact (T.spokes_compact b.val).isClosed.isOpen_compl.inter
      (isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _))

private theorem within_tube (h : x ∈ T.tube a) (dif : ¬ (a = b ∨ a = G.flip b)) :
    x ∉ T.spokes b ∧ infDist x (T.mid a) < infDist x (T.mid b) :=
  mem_iInter.mp h.2 ⟨b,dif⟩

private theorem mid_tube (a : G.Dart) : T.mid a ⊆ T.tube a := by
  intro z hz
  constructor
  · rintro ⟨v, eq⟩
    obtain ⟨t, ⟨lo, hi⟩, en⟩ := T.sub a hz
    exact A.avoids a v t lo hi (en.trans eq.symm)
  · apply mem_iInter.mpr
    rintro ⟨b,dif⟩
    refine ⟨fun e => dif (T.mid_spokes hz e), ?_⟩
    change infDist z (T.mid a) < infDist z (T.mid b)
    rw [infDist_zero_of_mem hz]
    exact ((T.compact b).isClosed.notMem_iff_infDist_pos ⟨_, T.left_mem b⟩).mp
      (fun e => dif (T.mid_meet hz e))

def route (a : G.Dart) : Set Point := T.spokes a ∪ T.tube a

theorem route_vertex (v : V) (h : p v ∈ T.route a) :
    v = a.val.1 ∨ v = a.val.2 := by
  rcases h with h | h
  · exact T.spokes_vertex v h
  · exact False.elim (h.1 ⟨v,rfl⟩)

theorem route_start (a : G.Dart) : p a.val.1 ∈ T.route a :=
  .inl (.inl (left_mem_segment _ _ _))

theorem route_meet (h : x ∈ T.route a) (k : x ∈ T.route b)
    (nv : ∀ v, x ≠ p v) : a = b ∨ a = G.flip b := by
  by_contra d
  have d' : ¬ (b = a ∨ b = G.flip a) := by
    rintro (e | e)
    · exact d (.inl e.symm)
    · exact d (.inr (by rw [e,G.flip_flip]))
  rcases h with h | h <;> rcases k with k | k
  · exact d (T.spokes_meet h k nv)
  · exact (T.within_tube k d').1 h
  · exact (T.within_tube h d).1 k
  · exact (T.within_tube h d).2.not_ge (T.within_tube k d').2.le

theorem route_travel [Finite V] (a : G.Dart) :
    ∃ n, Travel (T.route a) (p a.val.1) (p a.val.2) n := by
  obtain ⟨n,w⟩ := link_preconnected (T.connected a) (T.tube_open a)
    (T.mid_tube a) (T.left_mem a) (T.right_mem a)
  have first : seg (p a.val.1) (T.left a) ⊆ T.route a := fun _ h => .inl (.inl h)
  have last : seg (p a.val.2) (T.right a) ⊆ T.route a := fun _ h => .inl (.inr h)
  have middle := w.mono (show T.tube a ⊆ T.route a from fun _ h => .inr h)
  exact ⟨_, ((Travel.one first).append middle).append (Travel.one last).reverse⟩

end Negami.Plane.Trimmed
