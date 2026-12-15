import ArcDrawing

/-!
For a finite graph drawn by continuous curves, take disjoint disks
about its vertices that avoid every nonincident curve. For each dart
retain the part of the curve from its last meeting with the initial
sphere to its first subsequent meeting with the terminal sphere.
-/

noncomputable section
namespace Negami.Plane.ArcDrawing

open Set

variable {V : Type} {G : Graph V} {p : V → Point}

/-- The obstacles for a disk at `v` include both choices of orientation
of every edge not incident to `v`. -/
private def obstacles (A : ArcDrawing G p) (v : V) : Set Point :=
  p '' {w | w ≠ v} ∪
  ⋃ a : {d : G.Dart // d.val.1 ≠ v ∧ d.val.2 ≠ v}, A.curve a.val '' Icc 0 1

private theorem clearance [Finite V] (A : ArcDrawing G p) (v : V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ obstacles A v, δ ≤ dist z (p v) := by
  have closed : IsCompact (obstacles A v) := by
    apply IsCompact.union
    · exact ((Set.toFinite _).image p).isCompact
    · exact isCompact_iUnion fun a => isCompact_Icc.image_of_continuousOn (A.continuous a.val)
  have avoid : p v ∉ obstacles A v := by
    intro h
    rcases h with h | h
    · obtain ⟨w, hw, e⟩ := h
      exact hw (A.injective e)
    obtain ⟨⟨a, hs, ht⟩, t, ⟨lo, hi⟩, e⟩ := mem_iUnion.mp h
    change A.curve a t = p v at e
    rcases lo.eq_or_lt with rfl | lo
    · rw [A.start] at e
      exact hs (A.injective e)
    rcases hi.eq_or_lt with rfl | hi
    · rw [A.finish] at e
      exact ht (A.injective e)
    exact A.avoids a v t lo hi e
  obtain ⟨δ, pos, safe⟩ := Metric.isOpen_iff.mp closed.isClosed.isOpen_compl (p v) avoid
  exact ⟨δ, pos, fun z hz => le_of_not_gt fun e => safe (Metric.mem_ball.mpr e) hz⟩

private theorem radii [Finite V] (A : ArcDrawing G p) :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧
      (∀ u v, u ≠ v → r u + r v < dist (p u) (p v)) ∧
      ∀ (a : G.Dart) v, a.val.1 ≠ v → a.val.2 ≠ v →
        ∀ t ∈ Icc (0 : ℝ) 1, r v < dist (A.curve a t) (p v) := by
  let δ (v : V) := Classical.choose (A.clearance v)
  have pos (v : V) : 0 < δ v := (Classical.choose_spec (A.clearance v)).1
  have bound (v : V) : ∀ z ∈ obstacles A v, δ v ≤ dist z (p v) :=
    (Classical.choose_spec (A.clearance v)).2
  refine ⟨fun v => δ v / 3, fun v => by linarith [pos v], ?_, ?_⟩
  · intro u v ne
    have left := bound u (p v) (.inl ⟨v, ne.symm, rfl⟩)
    have right := bound v (p u) (.inl ⟨u, ne, rfl⟩)
    rw [dist_comm] at left
    linarith [pos u]
  · intro a v s t z hz
    have far := bound v (A.curve a z)
      (.inr (mem_iUnion.mpr ⟨⟨a,s,t⟩,z,hz,rfl⟩))
    linarith [pos v]


private theorem compact_level {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (c : ℝ) :
    IsCompact (Icc a b ∩ g ⁻¹' {c}) :=
  isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

private theorem last_level {g : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ga : g a < c) (gb : c < g b) :
    ∃ s ∈ Ioo a b, g s = c ∧ ∀ t ∈ Icc s b, c ≤ g t := by
  have meet : (Icc a b ∩ g ⁻¹' {c}).Nonempty := by
    obtain ⟨z, hz, eq⟩ := intermediate_value_Icc ab hg (show c ∈ Icc (g a) (g b) from
      ⟨ga.le, gb.le⟩)
    exact ⟨z, hz, eq⟩
  obtain ⟨s, ⟨⟨lo, hi⟩, eq⟩, last⟩ := (compact_level hg c).exists_isGreatest meet
  change g s = c at eq
  have as' : a < s := lo.lt_of_ne (by intro e; rw [e,eq] at ga; exact lt_irrefl _ ga)
  have sb : s < b := hi.lt_of_ne (by intro e; rw [← e,eq] at gb; exact lt_irrefl _ gb)
  refine ⟨s, ⟨as',sb⟩, eq, ?_⟩
  rintro t ⟨st,tb⟩
  rcases st.eq_or_lt with rfl | st
  · exact eq.ge
  apply le_of_not_gt
  intro below
  have sub := Icc_subset_Icc (as'.trans st).le (le_refl b)
  obtain ⟨w, hw, ew⟩ := intermediate_value_Icc tb (hg.mono sub)
    (show c ∈ Icc (g t) (g b) from ⟨below.le,gb.le⟩)
  exact (not_lt_of_ge (last (show w ∈ Icc a b ∩ g ⁻¹' {c} from ⟨sub hw,ew⟩)))
    (st.trans_le hw.1)

private theorem first_level {g : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ga : c < g a) (gb : g b < c) :
    ∃ s ∈ Ioo a b, g s = c ∧ ∀ t ∈ Icc a s, c ≤ g t := by
  have meet : (Icc a b ∩ g ⁻¹' {c}).Nonempty := by
    obtain ⟨z, hz, eq⟩ := intermediate_value_Icc' ab hg (show c ∈ Icc (g b) (g a) from
      ⟨gb.le, ga.le⟩)
    exact ⟨z, hz, eq⟩
  obtain ⟨s, ⟨⟨lo, hi⟩, eq⟩, first⟩ := (compact_level hg c).exists_isLeast meet
  change g s = c at eq
  have as' : a < s := lo.lt_of_ne (by intro e; rw [e,eq] at ga; exact lt_irrefl _ ga)
  have sb : s < b := hi.lt_of_ne (by intro e; rw [← e,eq] at gb; exact lt_irrefl _ gb)
  refine ⟨s, ⟨as',sb⟩, eq, ?_⟩
  rintro t ⟨at',ts⟩
  rcases ts.eq_or_lt with rfl | ts
  · exact eq.ge
  apply le_of_not_gt
  intro below
  have sub := Icc_subset_Icc (le_refl a) (ts.trans sb).le
  obtain ⟨w, hw, ew⟩ := intermediate_value_Icc' at' (hg.mono sub)
    (show c ∈ Icc (g t) (g a) from ⟨below.le,ga.le⟩)
  exact (not_lt_of_ge (first (show w ∈ Icc a b ∩ g ⁻¹' {c} from ⟨sub hw,ew⟩)))
    (hw.2.trans_lt ts)


private structure Span (A : ArcDrawing G p) (r : V → ℝ) (a : G.Dart) where
  s : ℝ
  t : ℝ
  lo : 0 < s
  between : s < t
  hi : t < 1
  initial : dist (A.curve a s) (p a.val.1) = r a.val.1
  terminal : dist (A.curve a t) (p a.val.2) = r a.val.2
  far : ∀ z ∈ Icc s t, ∀ v, r v ≤ dist (A.curve a z) (p v)

private theorem span_exists (A : ArcDrawing G p) (r : V → ℝ)
    (pos : ∀ v, 0 < r v)
    (sep : ∀ u v, u ≠ v → r u + r v < dist (p u) (p v))
    (away : ∀ (a : G.Dart) v, a.val.1 ≠ v → a.val.2 ≠ v →
      ∀ t ∈ Icc (0 : ℝ) 1, r v < dist (A.curve a t) (p v))
    (a : G.Dart) : Nonempty (Span A r a) := by
  have ne : a.val.1 ≠ a.val.2 := by
    intro eq
    have adj := a.property
    rw [eq] at adj
    exact G.loopless _ adj
  have separated := sep _ _ ne
  have cont (v : V) :
      ContinuousOn (fun z => dist (A.curve a z) (p v)) (Icc (0 : ℝ) 1) := by
    have dc : Continuous (fun y : Point => dist y (p v)) :=
      continuous_id.dist continuous_const
    exact dc.comp_continuousOn (A.continuous a)
  have low : dist (A.curve a 0) (p a.val.1) < r a.val.1 := by
    rw [A.start, dist_self]
    exact pos _
  have high : r a.val.1 < dist (A.curve a 1) (p a.val.1) := by
    rw [A.finish, dist_comm]
    exact (lt_add_of_pos_right _ (pos _)).trans separated
  obtain ⟨s, ⟨lo,hi⟩, initial, past⟩ :=
    last_level zero_le_one (cont a.val.1) low high
  have above : r a.val.2 < dist (A.curve a s) (p a.val.2) := by
    have tri := dist_triangle (p a.val.1) (A.curve a s) (p a.val.2)
    rw [dist_comm (p a.val.1) (A.curve a s), initial] at tri
    exact lt_of_add_lt_add_left (separated.trans_le tri)
  have below : dist (A.curve a 1) (p a.val.2) < r a.val.2 := by
    rw [A.finish, dist_self]
    exact pos _
  have sub := Icc_subset_Icc lo.le (le_refl (1 : ℝ))
  obtain ⟨t, ⟨st,t1⟩, terminal, future⟩ :=
    first_level hi.le ((cont a.val.2).mono sub) above below
  refine ⟨⟨s, t, lo, st, t1, initial, terminal, ?_⟩⟩
  intro z hz v
  by_cases sEq : a.val.1 = v
  · subst v
    exact past z (Icc_subset_Icc (le_refl s) t1.le hz)
  by_cases tEq : a.val.2 = v
  · subst v
    exact future z hz
  exact (away a v sEq tEq z (Icc_subset_Icc lo.le t1.le hz)).le

/-- Every finite continuous drawing admits simultaneous trimming at
the vertices, even if curves oscillate near their endpoints. -/
theorem trim [Finite V] (A : ArcDrawing G p) : Nonempty (Trimmed A) := by
  obtain ⟨r, pos, sep, away⟩ := A.radii
  let w (a : G.Dart) := Classical.choice (A.span_exists r pos sep away a)
  have cont (a : G.Dart) : ContinuousOn (A.curve a) (Icc (w a).s (w a).t) :=
    (A.continuous a).mono (Icc_subset_Icc (w a).lo.le (w a).hi.le)
  refine ⟨{
    r := r
    pos := pos
    sep := sep
    mid := fun a => A.curve a '' Icc (w a).s (w a).t
    left := fun a => A.curve a (w a).s
    right := fun a => A.curve a (w a).t
    compact := fun a => isCompact_Icc.image_of_continuousOn (cont a)
    connected := fun a => isPreconnected_Icc.image _ (cont a)
    sub := fun a => image_mono (Icc_subset_Ioo (w a).lo (w a).hi)
    outside := ?_
    left_mem := fun a => mem_image_of_mem _ (left_mem_Icc.mpr (w a).between.le)
    right_mem := fun a => mem_image_of_mem _ (right_mem_Icc.mpr (w a).between.le)
    left_dist := fun a => (w a).initial
    right_dist := fun a => (w a).terminal }⟩
  rintro a x ⟨z, hz, rfl⟩ v
  exact (w a).far z hz v

end Negami.Plane.ArcDrawing

#print axioms Negami.Plane.ArcDrawing.trim
