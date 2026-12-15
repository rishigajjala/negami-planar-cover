import DartRing

/-!
Rewire the matching of one edge type along a repeated facial triangle.
The affected darts are the arrivals of a chosen phase and their mates.
The rotation of every vertex, including each apex, stays fixed.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {G : Drawing R}
    {a b : List D} {x y : D}

def Drawing.leap (G : Drawing R) (x : D) := G.f (G.f (G.f x))

structure Switch (G : Drawing R) (a : List D) where
  ring : Ring G a
  root : D
  here : root ∈ a

namespace Switch

variable (S : Switch G a)

/-- Target ends of the links whose matching changes. -/
noncomputable def cuts := select (fun y => R.label y = R.label S.root) a

theorem mem : x ∈ S.cuts ↔ x ∈ a ∧ R.label x = R.label S.root := mem_select

theorem root_mem : S.root ∈ S.cuts := S.mem.mpr ⟨S.here,rfl⟩

theorem nd : S.cuts.Nodup := S.ring.nd.sublist filter_sublist

theorem sub : S.cuts ⊆ a := fun _ hx => (S.mem.mp hx).1

theorem dart : S.cuts ⊆ R.darts := fun _ hx => S.ring.sub (S.sub hx)

theorem forward (hx : x ∈ S.cuts) : G.leap x ∈ S.cuts := by
  obtain ⟨mx,e⟩ := S.mem.mp hx
  exact S.mem.mpr ⟨S.ring.next (S.ring.next (S.ring.next mx)),(S.ring.period _ mx).trans e⟩

theorem perm : On G.leap S.cuts := by
  have on := G.f_cycles.on
  exact (on.comp (on.comp on)).restrict R.vertices.nodup S.dart S.nd
    (fun _ hx => S.forward hx)

theorem leap_label (hx : x ∈ S.cuts) : R.label (G.leap x) = R.label x :=
  S.ring.period _ (S.sub hx)

theorem leap_mate (hx : x ∈ S.cuts) :
    R.label (G.mate (G.leap x)) = R.label (G.mate x) := by
  have mx := S.sub hx
  have my := S.sub (S.forward hx)
  rw [S.ring.entry my,S.ring.entry mx]
  exact (S.ring.same_phase mx my (S.leap_label hx)).2

noncomputable def back (x : D) : D :=
  if h : x ∈ S.cuts then Classical.choose (S.perm.surj h) else x

theorem back_spec (hx : x ∈ S.cuts) : S.back x ∈ S.cuts ∧ G.leap (S.back x) = x := by
  unfold back
  rw [dite_eq_left hx]
  exact Classical.choose_spec (S.perm.surj hx)

theorem back_leap (hx : x ∈ S.cuts) : S.back (G.leap x) = x := by
  obtain ⟨hy,e⟩ := S.back_spec (S.forward hx)
  exact S.perm.inj S.nd hy hx e

theorem back_label (hx : x ∈ S.cuts) : R.label (S.back x) = R.label x :=
  ((S.mem.mp (S.back_spec hx).1).2).trans (S.mem.mp hx).2.symm

theorem out (hx : x ∈ a) : G.mate x ∉ S.cuts :=
  fun k => S.ring.mate_out hx (S.sub k)

theorem cut_next (hx : x ∈ S.cuts) : G.f x ∉ S.cuts :=
  fun k => S.ring.ne (S.sub hx) ((S.mem.mp hx).2.trans (S.mem.mp k).2.symm)

theorem cut_skip (hx : x ∈ S.cuts) : G.f (G.f x) ∉ S.cuts :=
  fun k => S.ring.skip (S.sub hx) ((S.mem.mp hx).2.trans (S.mem.mp k).2.symm)

noncomputable def wire (x : D) : D :=
  if x ∈ S.cuts then G.mate (G.leap x)
  else if G.mate x ∈ S.cuts then S.back (G.mate x)
  else G.mate x

theorem wire_in (hx : x ∈ S.cuts) : S.wire x = G.mate (G.leap x) := by simp [wire,hx]

theorem wire_out (hx : x ∈ S.cuts) : S.wire (G.mate x) = S.back x := by
  simp [wire,S.out (S.sub hx),G.reverse _ (S.dart hx),hx]

theorem wire_same (hx : x ∉ S.cuts) (hy : G.mate x ∉ S.cuts) :
    S.wire x = G.mate x := by simp [wire,hx,hy]

theorem wired (hx : x ∈ R.darts) :
    S.wire x ∈ R.darts ∧ S.wire (S.wire x) = x ∧
      R.label (S.wire x) = R.label (G.mate x) := by
  by_cases m : x ∈ S.cuts
  · rw [S.wire_in m,S.wire_out (S.forward m), S.back_leap m]
    exact ⟨G.inside (S.dart (S.forward m)),rfl,S.leap_mate m⟩
  by_cases n : G.mate x ∈ S.cuts
  · have e : S.wire x = S.back (G.mate x) := by simp [wire,m,n]
    obtain ⟨hy,t⟩ := S.back_spec n
    rw [e,S.wire_in hy,t,G.reverse _ hx]
    exact ⟨S.dart hy,rfl,S.back_label n⟩
  · rw [S.wire_same m n,S.wire_same n (by rw [G.reverse _ hx]; exact m),G.reverse _ hx]
    exact ⟨G.inside hx,rfl,rfl⟩

noncomputable def changed : Matching R where
  mate := S.wire
  inside := fun _ hx => (S.wired hx).1
  reverse := fun _ hx => (S.wired hx).2.1
  across := by
    intro x hx
    rw [(S.wired hx).2.2]
    exact G.across _ hx
  distinct := by
    intro u hu
    have e : u.map (R.label ∘ S.wire) = u.map (R.label ∘ G.mate) :=
      map_congr_left (fun _ hx => (S.wired (R.vertices.sub hu hx)).2.2)
    rw [e]
    exact G.distinct _ hu

/-- The new face successor after the change of matching. -/
noncomputable def step := S.changed.full

theorem step_eq (hx : x ∈ R.darts) :
    S.step x = S.wire (G.mate (G.f x)) := by
  rw [G.f_back_all hx]
  rfl

theorem step_free (hx : x ∈ R.darts) (m : G.f x ∉ S.cuts)
    (n : G.mate (G.f x) ∉ S.cuts) : S.step x = G.f x := by
  have h := G.reverse _ (G.f_mem hx)
  rw [S.step_eq hx,S.wire_same n (by rw [h]; exact m),h]

theorem step_cut (hx : x ∈ R.darts) (m : G.f x ∈ S.cuts) :
    S.step x = S.back (G.f x) := by rw [S.step_eq hx,S.wire_out m]

theorem step_out (hx : x ∈ R.darts) (hy : y ∈ S.cuts) (e : G.f x = G.mate y) :
    S.step x = G.mate (G.leap y) := by
  rw [S.step_eq hx,e,G.reverse _ (S.dart hy),S.wire_in hy]

theorem step_first (hx : x ∈ S.cuts) : S.step x = G.f x :=
  S.step_free (S.dart hx) (S.cut_next hx) (S.out (S.ring.next (S.sub hx)))

theorem step_second (hx : x ∈ S.cuts) : S.step (G.f x) = G.f (G.f x) :=
  S.step_free (G.f_mem (S.dart hx)) (S.cut_skip hx)
    (S.out (S.ring.next (S.ring.next (S.sub hx))))

theorem step_third (hx : x ∈ S.cuts) : S.step (G.f (G.f x)) = x :=
  (S.step_cut (G.f_mem (G.f_mem (S.dart hx))) (S.forward hx)).trans (S.back_leap hx)

end Switch

end Negami.Darts
