import PhysicalModel

/-!
Faces to be contracted. The selected squares are tested on their
original four peripheral sectors, before any suppression.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

/-- Local rotation, reversal, inverse rotation and facial successor. -/
abbrev r := H.M.rot
abbrev m := H.M.mate
def s (x : D) := H.r (H.r (H.r x))
def f (x : D) := H.m (H.r x)
def nbr (x : D) := H.label (H.m x)

theorem vertices (x : D) : ∃ v ∈ H.M.nodes, x ∈ v :=
  mem_flatten.mp (H.M.atNodes.symm.subset (H.M.covers x))

theorem faces (x : D) : ∃ u ∈ H.M.faces, x ∈ u :=
  mem_flatten.mp (H.M.atFaces.symm.subset (H.M.covers x))

theorem fnd : H.M.faces.flatten.Nodup := H.M.atFaces.symm.nodup H.M.once

theorem vnd : H.M.nodes.flatten.Nodup := H.M.atNodes.symm.nodup H.M.once

theorem faceCycle {u : List D} (h : u ∈ H.M.faces) : Cycle H.f u := H.M.boundaries _ h
theorem nodeCycle {v : List D} (h : v ∈ H.M.nodes) : Cycle H.r v := H.M.rotations _ h

theorem node_four {v : List D} {x : D} (h : v ∈ H.M.nodes) (hx : x ∈ v) :
    turn v [x,H.r x,H.r (H.r x),H.s x] ∧ H.r (H.s x) = x := by
  obtain ⟨w,t,c⟩ := rotate_to (H.nodeCycle h) hx
  have size := t.perm.length_eq.symm.trans (H.degree v h)
  rcases w with _ | ⟨y,_|⟨z,_|⟨w,_|⟨a,t'⟩⟩⟩⟩ <;> simp at size
  have g := c.shift
  simp only [map_cons,map_nil,cons_append,nil_append,cons.injEq] at g
  obtain ⟨_,rfl,rfl,rfl,e,_⟩ := g
  exact ⟨t,e⟩

@[simp] theorem rs (x : D) : H.r (H.s x) = x := by
  obtain ⟨v,h,hx⟩ := H.vertices x
  exact (H.node_four h hx).2

@[simp] theorem sr (x : D) : H.s (H.r x) = x := H.rs x

theorem rrr (x : D) : H.r (H.r (H.r x)) = H.s x := rfl
@[simp] theorem rrrr (x : D) : H.r (H.r (H.r (H.r x))) = x := H.rs x

@[simp] theorem ss (x : D) : H.s (H.s x) = H.r (H.r x) := by simp [s]
@[simp] theorem mm (x : D) : H.m (H.m x) = x := H.M.mate_mate x

@[simp] theorem fs (x : D) : H.f (H.s x) = H.m x := by simp [f]
@[simp] theorem mf (x : D) : H.m (H.f x) = H.r x := by simp [f]
@[simp] theorem fsm (x : D) : H.f (H.s (H.m x)) = x := by simp
@[simp] theorem smf (x : D) : H.s (H.m (H.f x)) = x := by simp

theorem f_eq {x y : D} (e : H.f x = H.f y) : x = y := by
  simpa using congrArg (fun d => H.s (H.m d)) e

@[simp] theorem lab_r (x : D) : H.label (H.r x) = H.label x := H.same x
@[simp] theorem lab_s (x : D) : H.label (H.s x) = H.label x := by simp [s]
@[simp] theorem lab_f (x : D) : H.label (H.f x) = H.nbr (H.r x) := rfl
@[simp] theorem nbr_f (x : D) : H.nbr (H.f x) = H.label x := by simp [nbr]
@[simp] theorem nbr_m (x : D) : H.nbr (H.m x) = H.label x := by simp [nbr]

theorem nbr_ne (x : D) : axis (H.label x) ≠ axis (H.nbr x) := H.axis_ne _
theorem nbr_r (x : D) : axis (H.label x) ≠ axis (H.nbr (H.r x)) := by
  simpa using H.nbr_ne (H.r x)
theorem nbr_s (x : D) : axis (H.label x) ≠ axis (H.nbr (H.s x)) := by
  simpa using H.nbr_ne (H.s x)
theorem nbr_rr (x : D) : axis (H.label x) ≠ axis (H.nbr (H.r (H.r x))) := by
  simpa using H.nbr_ne (H.r (H.r x))

theorem nbr_nd (x : D) :
    [H.nbr x,H.nbr (H.r x),H.nbr (H.r (H.r x)),H.nbr (H.s x)].Nodup := by
  obtain ⟨v,h,hx⟩ := H.vertices x
  exact ((H.node_four h hx).1.perm.map H.nbr).nodup (H.distinct v h)

theorem nbr_dist (x : D) : H.nbr x ≠ H.nbr (H.r x) ∧
    H.nbr x ≠ H.nbr (H.r (H.r x)) ∧ H.nbr x ≠ H.nbr (H.s x) ∧
    H.nbr (H.r x) ≠ H.nbr (H.r (H.r x)) ∧ H.nbr (H.r x) ≠ H.nbr (H.s x) ∧
    H.nbr (H.r (H.r x)) ≠ H.nbr (H.s x) := by
  have h := H.nbr_nd x
  simp at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.1.1,h.2.1.2,h.2.2⟩

theorem four (x : D) :
    Four (H.label x) (H.nbr x) (H.nbr (H.r x)) (H.nbr (H.r (H.r x))) (H.nbr (H.s x)) := by
  intro y hy
  apply Classical.byContradiction
  intro e
  have nd := H.nbr_nd x
  let w := [H.nbr x,H.nbr (H.r x),H.nbr (H.r (H.r x)),H.nbr (H.s x)]
  let choices := alphabet.filter (fun t => decide (axis (H.label x) ≠ axis t))
  have size : choices.length = 4 :=
    (by decide : ∀ x : Letter, (alphabet.filter (fun t => decide (axis x ≠ axis t))).length = 4)
      (H.label x)
  have six (z : Letter) (h : axis (H.label x) ≠ axis z) : z ∈ choices :=
    mem_filter.mpr ⟨(by decide : ∀ z : Letter, z ∈ alphabet) z, decide_eq_true h⟩
  have all : y :: w ⊆ choices := by
    intro z hz
    simp only [w,mem_cons,not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact six _ hy
    · exact six _ (H.nbr_ne _)
    · exact six _ (H.nbr_r _)
    · exact six _ (H.nbr_rr _)
    · exact six _ (H.nbr_s _)
  have lt := (nodup_cons.mpr ⟨e,nd⟩).length_le_of_subset all
  simp [size] at lt

theorem single_mark (x : D) :
    ([x,H.r x,H.r (H.r x),H.s x].filter H.mark).length = 1 := by
  obtain ⟨v,h,hx⟩ := H.vertices x
  exact ((H.node_four h hx).1.perm.filter _).length_eq.symm.trans (H.one _ h)

theorem marked_near (x : D) : H.mark x = true ∨ H.mark (H.r x) = true ∨
    H.mark (H.r (H.r x)) = true ∨ H.mark (H.s x) = true := by
  have g := H.single_mark x
  by_cases a : H.mark x = true
  · exact .inl a
  by_cases b : H.mark (H.r x) = true
  · exact .inr (.inl b)
  by_cases c : H.mark (H.r (H.r x)) = true
  · exact .inr (.inr (.inl c))
  simp [a,b,c] at g
  cases d : H.mark (H.s x) <;> simp [d] at *

theorem all_labels {u : List D} (hu : u ∈ H.M.faces) {x : D} (hx : x ∈ u)
    (m : H.mark x = true) : ∀ i : Letter, i ∈ (u.filter H.mark).map H.label := by
  rcases mem_cons.mp hu with rfl | hi
  · exact H.outside
  obtain ⟨marks,e,st,_⟩ := H.partition _ hi
  have here : H.label x ∈ marks.map Prod.snd :=
    e ▸ mem_map_of_mem (mem_filter.mpr ⟨hx,m⟩)
  obtain ⟨a,ha,_⟩ := mem_map.mp here
  intro i
  rw [e]
  obtain ⟨q,mq,u⟩ := mem_map.mp ((st a ha).covers i)
  exact mem_map.mpr ⟨q,(mem_filter.mp mq).1,u⟩

theorem mark_size {u : List D} (hu : u ∈ H.M.faces) {x : D} (hx : x ∈ u)
    (m : H.mark x = true) : 6 ≤ u.length := by
  have sub : alphabet ⊆ (u.filter H.mark).map H.label :=
    fun i _ => H.all_labels hu hx m i
  have g := (by decide : alphabet.Nodup).length_le_of_subset sub
  rw [length_map] at g
  exact Nat.le_trans g (length_filter_le ..)

theorem outer_size : 6 ≤ H.M.outer.length := by
  obtain ⟨x,hx,_⟩ := mem_map.mp (H.outside 0)
  obtain ⟨mem,m⟩ := mem_filter.mp hx
  exact H.mark_size mem_cons_self mem m

end Negami.Peripheral
