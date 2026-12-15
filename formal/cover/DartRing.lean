import Octahedral

/-!
A ring is an unmarked facial cycle whose projected word repeats a
triangle. No assumption about simplicity of its projected word or
about its incidence with other faces is used.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {G : Drawing R}
    {a b : List D} {x y : D}

structure Ring (G : Drawing R) (a : List D) : Prop where
  face : a ∈ G.faces
  dark : ∀ x ∈ a, R.mark x = false
  long : 4 ≤ a.length
  period : ∀ x ∈ a, R.label (G.f (G.f (G.f x))) = R.label x

namespace Ring

variable (h : Ring G a)

theorem cycle (h : Ring G a) : Cycle G.f a := G.f_cycles.cycle _ h.face
theorem nd (h : Ring G a) : a.Nodup := G.f_cycles.part h.face
theorem sub (h : Ring G a) : a ⊆ R.darts := G.f_cycles.sub h.face
theorem next (h : Ring G a) : Closed G.f a := cycle_closed h.cycle

theorem ne (h : Ring G a) (hx : x ∈ a) : R.label x ≠ R.label (G.f x) :=
  G.f_ne (h.sub hx) (h.dark _ hx)

theorem skip (h : Ring G a) (hx : x ∈ a) : R.label x ≠ R.label (G.f (G.f x)) :=
  G.f_skip (h.sub hx) (h.dark _ hx) (h.dark _ (h.next hx))

theorem entry (h : Ring G a) (hx : x ∈ a) : R.label (G.mate x) = R.label (G.f (G.f x)) := by
  obtain ⟨z,hz,rfl⟩ := On.surj h.cycle.perm hx
  rw [G.f_back (h.sub hz) (h.dark _ hz),R.same z (h.sub hz),h.period _ hz]

theorem no_return (h : Ring G a) (hx : x ∈ a) : G.f (G.f (G.f x)) ≠ x := by
  intro eq
  have tri : Cycle G.f [x,G.f x,G.f (G.f x)] :=
    ⟨by simp,x,by apply Chain.cons; apply Chain.cons; apply Chain.cons; rw [eq]; exact .nil _⟩
  have nd : [x,G.f x,G.f (G.f x)].Nodup := by
    apply map_nd (f := R.label)
    simp [h.ne hx,h.skip hx,h.ne (h.next hx)]
  have t := (cycle_perm h.cycle tri h.nd nd hx mem_cons_self).length_eq
  have n := h.long
  simp at t
  omega

/-- Root the cyclic sequence at any dart of a prescribed phase. -/
theorem blocks (h : Ring G a) (hx : x ∈ a) (hy : y ∈ a) :
    ∃ t ∈ a, R.label t = R.label x ∧ R.label (G.f t) = R.label (G.f x) ∧
      R.label (G.f (G.f t)) = R.label (G.f (G.f x)) ∧
      (y = t ∨ y = G.f t ∨ y = G.f (G.f t)) := by
  let P := fun y => ∃ t ∈ a, R.label t = R.label x ∧ R.label (G.f t) = R.label (G.f x) ∧
      R.label (G.f (G.f t)) = R.label (G.f (G.f x)) ∧
      (y = t ∨ y = G.f t ∨ y = G.f (G.f t))
  have start : P x := ⟨x,hx,rfl,rfl,rfl,.inl rfl⟩
  refine cycle_all h.cycle hx start ?_ y hy
  intro z _ hw
  obtain ⟨t,ht,e₀,e₁,e₂,rfl | rfl | rfl⟩ := hw
  · exact ⟨_,ht,e₀,e₁,e₂,.inr (.inl rfl)⟩
  · exact ⟨_,ht,e₀,e₁,e₂,.inr (.inr rfl)⟩
  · exact ⟨_,h.next (h.next (h.next ht)),(h.period _ ht).trans e₀,
      (h.period _ (h.next ht)).trans e₁,(h.period _ (h.next (h.next ht))).trans e₂,.inl rfl⟩

theorem same_phase (h : Ring G a) (hx : x ∈ a) (hy : y ∈ a) (e : R.label y = R.label x) :
    R.label (G.f y) = R.label (G.f x) ∧
    R.label (G.f (G.f y)) = R.label (G.f (G.f x)) := by
  obtain ⟨t,ht,e₀,e₁,e₂,rfl | rfl | rfl⟩ := h.blocks hx hy
  · exact ⟨e₁,e₂⟩
  · exact False.elim (h.ne ht (e₀.trans e.symm))
  · exact False.elim (h.skip ht (e₀.trans e.symm))

theorem mate_out (h : Ring G a) (hx : x ∈ a) : G.mate x ∉ a := by
  intro hy
  have he := h.entry hy
  rw [G.reverse x (h.sub hx)] at he
  have t := (h.same_phase hx (h.next (h.next hy)) he.symm).1
  rw [h.period _ hy,G.f_dark (h.sub hx) (h.dark _ hx)] at t
  exact G.toMatching.ray_change (h.sub hx) t.symm

theorem of_no_window (G : Drawing R) (nd : a.Nodup) (sub : a ⊆ R.darts)
    (path : Cycle G.toMatching.plain a) (dark : ∀ x ∈ a, R.mark x = false)
    (long : 4 ≤ a.length) (bad : ¬Ordinary.Window (a.map R.label)) :
    ∃ b, Ring G b := by
  have cyc : Cycle G.f a := cycle_congr path (fun _ hm => (G.f_dark (sub hm) (dark _ hm)).symm)
  have cl := cycle_closed cyc
  have period (x : D) (hx : x ∈ a) : R.label (G.f (G.f (G.f x))) = R.label x := by
    apply Classical.byContradiction
    intro he
    obtain ⟨l,r,e,t⟩ := cycle_four cyc hx long
    apply bad
    refine ⟨l.map R.label, r.map R.label, by rw [e,map_append], ?_⟩
    have ne (z : D) (hz : z ∈ a) := G.f_ne (sub hz) (dark _ hz)
    have skip (z : D) (hz : z ∈ a) := G.f_skip (sub hz) (dark _ hz) (dark _ (cl hz))
    rw [← map_append, ← map_take,t]
    simp [ne _ hx,ne _ (cl hx),ne _ (cl (cl hx)),skip _ hx,skip _ (cl hx),Ne.symm he]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ cyc.nonempty
  obtain ⟨b,hb,mx⟩ := G.f_cycles.locate (sub hx)
  have e := cycle_perm (G.f_cycles.cycle _ hb) cyc (G.f_cycles.part hb) nd mx hx
  exact ⟨b,hb,fun _ h => dark _ (e.subset h),by rw [e.length_eq]; exact long,
    fun _ h => period _ (e.subset h)⟩

end Ring

end Negami.Darts
