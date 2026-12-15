import Peripheral
import DartReturn

/-!
A cover of K₁,₂,₂,₂ as a finite rotation system with positive
total Euler characteristic.
Its darts include the two directions of every spoke. The six ordinary
labels come in opposite pairs, and none is the seventh label.

No connectivity, simplicity of facial walks, extremality or component
separation is included in the input. The local permutation requirement
is the usual neighborhood bijection.
-/

namespace Negami

open List Weights Words Darts

def octNeighbors (a : Letter) : List Letter :=
  alphabet.filter (fun b => decide (axis a ≠ axis b))

def kNeighbors : Option Letter → List (Option Letter)
  | none => alphabet.map some
  | some a => none :: (octNeighbors a).map some

theorem oct_degree : ∀ a : Letter, (octNeighbors a).length = 4 := by decide
theorem oct_adj : ∀ a b : Letter, b ∈ octNeighbors a ↔ axis a ≠ axis b := by decide
theorem oct_distinct : ∀ a : Letter, (octNeighbors a).Nodup := by decide
theorem k_distinct (a : Option Letter) : (kNeighbors a).Nodup := by
  cases a with
  | none => decide
  | some i => exact (by decide : ∀ i : Letter, (kNeighbors (some i)).Nodup) i

structure KMap (D : Type) where
  M : Incidence D
  label : D → Option Letter
  same : ∀ x, label (M.rot x) = label x
  neighbors : ∀ v ∈ M.nodes, ∀ x ∈ v, v.map (label ∘ M.mate) ~ kNeighbors (label x)
  euler : M.links.length < M.nodes.length + M.faces.length

namespace Darts

variable {D : Type} {p : D → D} {d a : List D} {A : List (List D)} {x : D}

theorem Cycles.not_fixed (h : Cycles p d A) (ha : a ∈ A) (hx : x ∈ a)
    (size : 2 ≤ a.length) : p x ≠ x := by
  intro e
  have one : Cycle p [x] := ⟨by simp, x, by apply Chain.cons; rw [e]; exact .nil _⟩
  have eq := (cycle_perm (h.cycle _ ha) one (h.part ha) (by simp) hx mem_cons_self).length_eq
  simp only [length_cons, length_nil] at eq
  omega

/-- Peripheral rotations with the surviving apex order at the marked
sectors. The edge matching is kept separate to permit a local change. -/
structure Layout (D : Type) where
  darts : List D
  rot : D → D
  apex : D → D
  mark : D → Bool
  label : D → Letter
  nodes : List (List D)
  groups : List (List D)
  vertices : Cycles rot darts nodes
  stars : Cycles apex darts groups
  same : ∀ x ∈ darts, label (rot x) = label x
  degree : ∀ a ∈ nodes, a.length = 4
  one : ∀ a ∈ nodes, (a.filter mark).length = 1
  fixed : ∀ x ∈ darts, mark x = false → apex x = x
  star : ∀ a ∈ groups,
    ((∀ x ∈ a, mark x = true) ∧ Perfect (a.map label)) ∨
    (∃ x, a = [x] ∧ mark x = false)

structure Matching (R : Layout D) where
  mate : D → D
  inside : Closed mate R.darts
  reverse : ∀ x ∈ R.darts, mate (mate x) = x
  across : ∀ x ∈ R.darts, axis (R.label x) ≠ axis (R.label (mate x))
  distinct : ∀ a ∈ R.nodes, (a.map (R.label ∘ mate)).Nodup

/-- The count inequality is positive total Euler characteristic of
the full map. It allows disconnected maps during matching changes. -/
structure Drawing (R : Layout D) extends Matching R where
  faces : List (List D)
  traced : Cycles ((mate ∘ R.rot) ∘ R.apex) R.darts faces
  positive : 3 * R.darts.length < 2 * (R.nodes.length + R.groups.length + faces.length)

end Darts

namespace KMap

open Classical

variable {D : Type} (G : KMap D)

def ray (x : D) := G.label (G.M.mate x)
def face := G.M.mate ∘ G.M.rot
def site (x : D) : Prop := G.label x ≠ none
def keep (x : D) : Prop := G.site x ∧ G.ray x ≠ none
def lit (x : D) : Bool := G.ray (G.M.rot x) == none
def shade (x : D) : Letter := (G.label x).getD 0
def turn (x : D) := if G.lit x then G.M.rot (G.M.rot x) else G.M.rot x

theorem vertices : Cycles G.M.rot G.M.ports G.M.nodes :=
  ⟨G.M.once,G.M.atNodes,G.M.rotations⟩

theorem boundaries : Cycles G.face G.M.ports G.M.faces :=
  ⟨G.M.once,G.M.atFaces,G.M.boundaries⟩

theorem all_darts (x : D) : x ∈ G.M.ports := G.M.covers _

theorem stable : Stable G.M.rot G.M.ports G.site := by
  intro x _
  simp [site, G.same]

theorem vertex_mem (x : D) : ∃ a ∈ G.M.nodes, x ∈ a :=
  G.vertices.locate (G.all_darts x)

theorem label_at {a : List D} (ha : a ∈ G.M.nodes) {x y : D}
    (hx : x ∈ a) (hy : y ∈ a) : G.label y = G.label x := by
  have s : Stable G.M.rot G.M.ports (fun z => G.label z = G.label x) :=
    fun z _ => by simp [G.same]
  exact (s.reach G.vertices.on.closed (G.all_darts x)
    (cycle_reach (G.vertices.cycle _ ha) hx hy)).mp rfl

theorem degree {a : List D} (ha : a ∈ G.M.nodes) {x : D} (hx : x ∈ a) :
    a.length = if G.label x = none then 6 else 5 := by
  have e := (G.neighbors a ha x hx).length_eq
  rw [length_map] at e
  rw [e]
  cases G.label x with
  | none => rfl
  | some i => simp [kNeighbors, oct_degree]

theorem rot_ne (x : D) : G.M.rot x ≠ x := by
  obtain ⟨a, ha, hx⟩ := G.vertex_mem x
  exact G.vertices.not_fixed ha hx (by rw [G.degree ha hx]; split <;> decide)

theorem rays {a : List D} (ha : a ∈ G.M.nodes) : (a.map G.ray).Nodup := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (G.vertices.cycle _ ha).nonempty
  exact (G.neighbors _ ha _ hx).symm.nodup (k_distinct _)

theorem ray_change (x : D) : G.ray (G.M.rot x) ≠ G.ray x := by
  obtain ⟨a,ha,hx⟩ := G.vertex_mem x
  exact fun e => G.rot_ne x (map_inj (G.rays ha)
    (cycle_closed (G.vertices.cycle _ ha) hx) hx e)

theorem adjacent (x : D) : G.ray x ∈ kNeighbors (G.label x) := by
  obtain ⟨a,ha,hx⟩ := G.vertex_mem x
  exact (G.neighbors _ ha _ hx).subset (mem_map_of_mem hx)

theorem apex_leaf {x : D} (h : ¬G.site x) : G.ray x ≠ none := by
  have e : G.label x = none := Classical.byContradiction h
  have t := G.adjacent x
  rw [e] at t
  intro k
  rw [k] at t
  simp [kNeighbors] at t

theorem next_site (x : D) : G.site (G.M.rot x) ↔ G.site x := by simp [site,G.same]

theorem keep_mate {x : D} (h : G.keep x) : G.keep (G.M.mate x) := by
  refine ⟨h.2, ?_⟩
  simp only [ray, G.M.mate_mate]
  exact h.1

theorem after_spoke {x : D} (h : G.site x) (s : G.ray x = none) :
    G.keep (G.M.rot x) :=
  ⟨(G.next_site x).mpr h, fun e => G.ray_change x (e.trans s.symm)⟩

theorem lit_iff (x : D) : G.lit x = true ↔ G.ray (G.M.rot x) = none := by simp [lit]

theorem dark_iff (x : D) : G.lit x = false ↔ G.ray (G.M.rot x) ≠ none := by
  cases e : G.ray (G.M.rot x) <;> simp [lit,e]

theorem turn_first {x : D} (h : G.keep x) :
    First G.M.rot G.keep x (G.turn x) := by
  have hs := (G.next_site x).mpr h.1
  unfold turn
  split
  · rename_i e
    have k := (G.lit_iff x).mp e
    exact First.skip_one (fun t => t.2 k) (G.after_spoke hs k)
  · rename_i e
    exact First.now ⟨hs, fun t => e ((G.lit_iff x).mpr t)⟩

theorem turn_same (x : D) : G.shade (G.turn x) = G.shade x := by
  unfold shade turn
  split <;> simp [G.same]

theorem axis_ne {x : D} (h : G.keep x) :
    axis (G.shade x) ≠ axis (G.shade (G.M.mate x)) := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h.1
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp h.2
  have t := G.adjacent x
  rw [hi, hj] at t
  change G.label (G.M.mate x) = some j at hj
  simpa [shade, hi, hj] using ((oct_adj i j).mp (by simpa [kNeighbors] using t))

theorem face_spoke {x : D} (h : G.site x) (s : G.ray x = none) :
    G.keep (G.face x) := G.keep_mate (G.after_spoke h s)

theorem apex_next {x : D} (h : ¬G.site x) :
    G.site (G.face x) ∧ G.ray (G.face x) = none := by
  have n : ¬ G.site (G.M.rot x) := fun e => h ((G.next_site x).mp e)
  refine ⟨G.apex_leaf n, ?_⟩
  simp only [face, Function.comp_apply, ray, G.M.mate_mate]
  exact Classical.byContradiction n

theorem face_hits {a : List D} (ha : a ∈ G.M.faces) : ∃ x ∈ a, G.keep x := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (G.boundaries.cycle _ ha).nonempty
  have cl := cycle_closed (G.boundaries.cycle _ ha)
  by_cases hs : G.site x
  · by_cases s : G.ray x = none
    · exact ⟨_, cl hx, G.face_spoke hs s⟩
    · exact ⟨x,hx,hs,s⟩
  · obtain ⟨hy,s⟩ := G.apex_next hs
    exact ⟨_, cl (cl hx), G.face_spoke hy s⟩

end KMap

end Negami
