import SearchSegments

/-!
# Copying the retained steps to the three layers

The vertex names here are pairs. The dense integer renumbering of vertices in
the verifier is not needed. The roots are deduplicated in closing-step order.
-/

namespace Negami.Search

inductive Layer where
  | start | middle | done
  deriving DecidableEq, Repr

abbrev Layered (V : Type) := V × Layer

namespace Layer

variable {V L : Type} {G C H es fs : Edges V L} {s t : V}
  {k : Scale} {post : V → Bool}

def liftEdge (i j : Layer) (a : Edge V L) : Edge (Layered V) L :=
  ⟨(a.src, i), (a.dst, j), a.label, a.price, a.lower⟩

def graph (G C : Edges V L) : Edges (Layered V) L :=
  (G.map (liftEdge start start) ++ G.map (liftEdge middle middle)) ++
  (C.map (liftEdge start middle) ++ C.map (liftEdge middle done))

def roots [DecidableEq V] (C : Edges V L) : Roots (Layered V) :=
  (C.map (fun a => ((a.dst, start), (a.dst, done)))).eraseDups

theorem root_mem [DecidableEq V] (hs : Boundary C s) :
    ((s, start), (s, done)) ∈ roots C := by
  obtain ⟨a, ha, rfl⟩ := hs
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem terminal (s : V) (a : Edge (Layered V) L) (ha : a ∈ graph G C) :
    a.src ≠ (s, done) := by
  simp only [graph, List.mem_append, List.mem_map] at ha
  rcases ha with (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) | (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) <;>
    simp [liftEdge]

theorem prices (ok : Prices k post G) (cl : Prices k post C) :
    Prices k (fun x => post x.1) (graph G C) := by
  intro a ha
  simp only [graph, List.mem_append, List.mem_map] at ha
  rcases ha with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
  · exact ok e he
  · exact ok e he
  · exact cl e he
  · exact cl e he

@[simp] theorem lift_cost (i j : Layer) (as : Edges V L) :
    cost (as.map (liftEdge i j)) = cost as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [cost, liftEdge, ih]

@[simp] theorem lift_labels (i j : Layer) (as : Edges V L) :
    labels (as.map (liftEdge i j)) = labels as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [labels, liftEdge] at ih ⊢

theorem place (w : Segment G C s t es) (i j : Layer)
    (ordinary : ∀ a ∈ G, liftEdge i i a ∈ graph G C)
    (closing : ∀ a ∈ C, liftEdge i j a ∈ graph G C) :
    ∃ as, Walk (graph G C) (s, i) (t, j) as ∧
      cost as = cost es ∧ labels as = labels es ∧ as ≠ [] := by
  cases w with
  | @close pref a first last =>
    have w₁ : Walk (graph G C) (s, i) (a.src, i) (pref.map (liftEdge i i)) := by
      apply (first.map (fun x => (x, i)) (liftEdge i i) (fun _ => rfl) (fun _ => rfl)).mono
      intro e he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      exact ordinary u hu
    have w₂ : Walk (graph G C) (a.src, i) (a.dst, j) [liftEdge i j a] :=
      .cons (closing a last) (.nil _)
    refine ⟨_, w₁.append w₂, ?_, ?_, ?_⟩
    · rw [cost_append, lift_cost, cost_append]
      rfl
    · rw [labels_append, lift_labels, labels_append]
      rfl
    · simp

/-- A return made of two retained segments supplies a nonempty witness
between one of the listed pairs. The equality on label lists also preserves
the frame before every step and every mark read in that frame. -/
theorem lift_pair [DecidableEq V] (w : Segment G C s t es) (r : Segment G C t s fs) :
    ((s, start), (s, done)) ∈ roots C ∧
    ∃ as, Walk (graph G C) (s, start) (s, done) as ∧
      cost as = cost (es ++ fs) ∧ labels as = labels (es ++ fs) ∧ as ≠ [] := by
  obtain ⟨xs, wx, cx, lx, nx⟩ := place w start middle
    (fun a ha => List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨a, ha, rfl⟩)))))
    (fun a ha => List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨a, ha, rfl⟩)))))
  obtain ⟨ys, wy, cy, ly, ny⟩ := place r middle done
    (fun a ha => List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)))))
    (fun a ha => List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)))))
  exact ⟨root_mem r.end_boundary, _, wx.append wy,
    by rw [cost_append, cost_append, cx, cy],
    by rw [labels_append, labels_append, lx, ly], by simp [nx]⟩

/-- Every walk to a specified terminal projects to zero, one or two segments,
according to the layer in which the walk begins. -/
def Project (G C : Edges V L) (x : Layered V) (t : V) (as : Edges (Layered V) L) : Prop :=
  match x.2 with
  | done => x.1 = t ∧ as = []
  | middle => ∃ fs, Segment G C x.1 t fs ∧ cost as = cost fs ∧ labels as = labels fs
  | start => ∃ u es fs, Segment G C x.1 u es ∧ Segment G C u t fs ∧
      cost as = cost (es ++ fs) ∧ labels as = labels (es ++ fs)

theorem project {x y : Layered V} {as : Edges (Layered V) L}
    (w : Walk (graph G C) x y as) (goal : y = (t, done)) : Project G C x t as := by
  induction w with
  | nil => rw [goal]; exact ⟨rfl, rfl⟩
  | @cons a _ as ha tail ih =>
    specialize ih goal
    simp only [graph, List.mem_append, List.mem_map] at ha
    rcases ha with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · obtain ⟨u, es, fs, ew, fw, c, l⟩ := ih
      refine ⟨u, e :: es, fs, ew.cons he, fw, ?_, ?_⟩
      · rw [List.cons_append, cost, cost, c]
        rfl
      · simp [labels] at l
        simp [labels, liftEdge, l]
    · obtain ⟨fs, fw, c, l⟩ := ih
      refine ⟨e :: fs, fw.cons he, ?_, ?_⟩
      · rw [cost, cost, c]
        rfl
      · simp [labels] at l
        simp [labels, liftEdge, l]
    · obtain ⟨fs, fw, c, l⟩ := ih
      refine ⟨e.dst, [e], fs, Segment.singleton he, fw, ?_, ?_⟩
      · simp [cost, liftEdge, c]
      · simp [labels] at l
        simp [labels, liftEdge, l]
    · obtain ⟨eq, rfl⟩ := ih
      change e.dst = t at eq
      subst t
      exact ⟨[e], Segment.singleton he, rfl, rfl⟩

end Layer

end Negami.Search
