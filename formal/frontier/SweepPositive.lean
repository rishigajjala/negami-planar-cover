import Sweep
import SweepBand

/-!
Construct vertex rotations from a sweep by working from right to left.
The current list of active darts is one auxiliary rotation. At each
step it is expanded into the next auxiliary rotation and the permanent
rotation at the current vertex. The auxiliary rotation disappears
at the left end.
-/

namespace Negami.Graph

open List Darts Frontier

variable {V : Type} {G : Graph V} {vs : List V}
    {a l r i o : List G.Dart} {A : List (List G.Dart)} {x : V}

/-- All origins in the frontier have already been passed. -/
private structure Passed (G : Graph V) (l : List G.Dart) (vs : List V) : Prop where
  uniq : l.Nodup
  behind : ∀ d ∈ l, d.val.1 ∉ vs

private theorem Passed.step (h : Passed G (l ++ i ++ r) (x :: vs)) (nx : x ∉ vs)
    (here : ∀ d : G.Dart, d.val.1 = x ↔ d ∈ i.map G.flip ++ o)
    (nd : (i.map G.flip ++ o).Nodup) :
    Passed G (l ++ o ++ r) vs := by
  have src (d) (hd : d ∈ o) : d.val.1 = x :=
    (here d).mpr (mem_append_right _ hd)
  have sub : l ++ r <+ l ++ i ++ r :=
    (append_sublist_append_right r).mpr (sublist_append_left _ _)
  have e : l ++ o ++ r ~ o ++ (l ++ r) := by
    rw [← append_assoc]
    exact perm_append_comm.append_right _
  constructor
  · apply e.symm.nodup
    refine nodup_append.mpr ⟨(nodup_append.mp nd).2.1, h.uniq.sublist sub, ?_⟩
    intro d hd t ht eq
    subst t
    exact h.behind _ (sub.subset ht) (mem_cons.mpr (.inl (src d hd)))
  · intro d hd
    rcases mem_append.mp (e.subset hd) with ho | hb
    · rw [src d ho]
      exact nx
    · exact fun hv => h.behind _ (sub.subset hb) (mem_cons_of_mem x hv)

/-- The permanent rotations contain exactly the origin classes in
the suffix of events, with no list for an isolated vertex. -/
private structure Packed (G : Graph V) (vs : List V) (A : List (List G.Dart)) : Prop where
  covers : ∀ d : G.Dart, d ∈ A.flatten ↔ d.val.1 ∈ vs
  groups : ∀ a ∈ A, ∀ d ∈ a, ∀ t : G.Dart, t ∈ a ↔ t.val.1 = d.val.1

private theorem Packed.step (h : Packed G vs A)
    (here : ∀ d : G.Dart, d ∈ a ↔ d.val.1 = x) :
    Packed G (x :: vs) (cap a A) := by
  constructor
  · intro d
    rw [cap_flatten, mem_append, here, h.covers, mem_cons]
  · intro b hb
    by_cases he : a = []
    · subst a
      exact h.groups b hb
    rw [cap_nonempty he] at hb
    rcases mem_cons.mp hb with rfl | hb
    · intro d hd t
      rw [(here _).mp hd, here]
    · exact h.groups b hb

private theorem Sweep.realize {last : List G.Dart} (sw : G.Sweep l vs last)
    (stop : last = []) (once : vs.Nodup) (past : Passed G l vs) :
    ∃ A, Packed G vs A ∧ Admits G.flip (cap l A) := by
  induction sw with
  | nil xs =>
    subst xs
    exact ⟨[], ⟨by simp, by simp⟩, .empty _⟩
  | @step x l i o r tail vs here nd _ ih =>
    obtain ⟨nx, nv⟩ := nodup_cons.mp once
    obtain ⟨A, packed, adm⟩ := ih stop nv (past.step nx here nd)
    let a := o ++ (i.map G.flip).reverse
    have loc (d : G.Dart) : d ∈ a ↔ d.val.1 = x := by
      rw [here]
      exact (show d ∈ o ++ (i.map G.flip).reverse ↔ d ∈ i.map G.flip ++ o by
        rw [mem_append, mem_reverse, mem_append, or_comm])
    have full := packed.step loc
    have na : a.Nodup :=
      (perm_append_comm.trans ((reverse_perm _).symm.append_left _)).nodup nd
    have nA : A.flatten.Nodup := by
      have flat := adm.nodup
      rw [cap_flatten] at flat
      exact (nodup_append.mp flat).2.1
    have both : (a ++ A.flatten).Nodup := by
      refine nodup_append.mpr ⟨na, nA, ?_⟩
      intro d hd t ht eq
      subst t
      have hv := (packed.covers d).mp ht
      rw [(loc d).mp hd] at hv
      exact nx hv
    refine ⟨_, full, adm.interval G.flip_flip (i := i) ?_⟩
    refine nodup_append.mpr ⟨past.uniq, both, ?_⟩
    intro d hd t ht eq
    subst t
    exact past.behind d hd ((full.covers d).mp (by rw [cap_flatten]; exact ht))

/-- A finite graph with a sweep and an edge has a rotation with positive
Euler characteristic. The face count includes disconnected components. -/
theorem SweepPlanar.positive (h : G.SweepPlanar) (a : G.Dart) :
    ∃ R : G.Rotation, R.edgeCount < R.vertexCount + R.faceCount := by
  obtain ⟨vs, once, all, sw⟩ := h
  obtain ⟨A, packed, d, p, F, r, s, good⟩ := sw.realize rfl once ⟨by simp, by simp⟩
  rw [cap_nil] at r good
  have every (z : G.Dart) : z ∈ d :=
    r.cover.subset ((packed.covers z).mpr (all _))
  have cyclic (x y : G.Dart) : Reach p x y ↔ x.val.1 = y.val.1 := by
    obtain ⟨b, hb, hx⟩ := r.locate (every x)
    rw [r.class_iff hb hx, packed.groups b hb x hx y, eq_comm]
  let R : G.Rotation := ⟨d, r.nodup, every, p, r.on, cyclic⟩
  refine ⟨R, ?_⟩
  unfold Rotation.vertexCount Rotation.faceCount
  rw [R.node_cycles.length_eq r, R.face_cycles.length_eq s]
  exact good (length_pos_of_mem (every a))

end Negami.Graph
