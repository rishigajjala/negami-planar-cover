import DartSwitch

/-!
The surgery gains one unmarked triangular face per cut. The faces on
the reverse sides may coincide. We keep every unaffected cycle intact
and only bound the number of cycles that the surgery could destroy.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {p : D → D} {R : Layout D} {G : Drawing R}
    {a b d : List D} {A B : List (List D)} {x y : D}

theorem On.rest (h : On p d) (e : d ~ a ++ b) (part : On p a) : On p b := by
  have t := ((e.symm.map p).trans h).trans e
  rw [map_append] at t
  exact (perm_append_left_iff a).mp ((Perm.symm part |>.append_right _).trans t)

theorem touch_count (h : A.flatten.Nodup) (meet : ∀ a ∈ A, ∃ x ∈ d, x ∈ a) :
    A.length ≤ d.length := by
  induction A generalizing d with
  | nil => simp
  | cons a A ih =>
    obtain ⟨x,hx,mx⟩ := meet _ mem_cons_self
    have nd := nodup_append.mp h
    have t : A.length ≤ (d.erase x).length := by
      apply ih nd.2.1
      intro b hb
      obtain ⟨y,hy,my⟩ := meet _ (mem_cons_of_mem _ hb)
      have ne := (nd.2.2 _ mx y (mem_flatten.mpr ⟨b,hb,my⟩)).symm
      exact ⟨y,(mem_erase_of_ne ne).mpr hy,my⟩
    rw [length_erase_of_mem hx] at t
    have pos := length_pos_of_mem hx
    rw [length_cons]
    omega

def Drawing.triple (G : Drawing R) (x : D) := [x,G.f x,G.f (G.f x)]

namespace Switch

variable (S : Switch G a)

noncomputable def fans := S.cuts.map G.triple

theorem triple_cycle (hx : x ∈ S.cuts) : Cycle S.step (G.triple x) := by
  refine ⟨by simp [Drawing.triple],x,?_⟩
  unfold Drawing.triple
  apply Chain.cons
  rw [S.step_first hx]
  apply Chain.cons
  rw [S.step_second hx]
  apply Chain.cons
  rw [S.step_third hx]
  exact .nil _

theorem triple_sub (hx : x ∈ S.cuts) : G.triple x ⊆ a := by
  intro z hz
  simp only [Drawing.triple,mem_cons,not_mem_nil,or_false] at hz
  have t := S.sub hx
  rcases hz with rfl | rfl | rfl
  · exact t
  · exact S.ring.next t
  · exact S.ring.next (S.ring.next t)

theorem triple_one (hx : x ∈ S.cuts) (hy : y ∈ S.cuts) (h : y ∈ G.triple x) : y = x := by
  simp only [Drawing.triple,mem_cons,not_mem_nil,or_false] at h
  rcases h with e | e | e
  · exact e
  · exact False.elim (S.cut_next hx (e ▸ hy))
  · exact False.elim (S.cut_skip hx (e ▸ hy))

theorem triple_nd (hx : x ∈ S.cuts) : (G.triple x).Nodup := by
  have t := S.sub hx
  apply map_nd (f := R.label)
  simp [Drawing.triple,S.ring.ne t,S.ring.skip t,S.ring.ne (S.ring.next t)]

theorem fans_nd : S.fans.flatten.Nodup := by
  suffices aux : ∀ l : List D, l ⊆ S.cuts → l.Nodup → (l.map G.triple).flatten.Nodup by
    exact aux _ (Subset.refl _) S.nd
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro sub nd
    obtain ⟨nx,nl⟩ := nodup_cons.mp nd
    have hx := sub mem_cons_self
    have sl : l ⊆ S.cuts := fun _ h => sub (mem_cons_of_mem _ h)
    rw [map_cons,flatten_cons]
    refine nodup_append.mpr ⟨S.triple_nd hx, ih sl nl, ?_⟩
    intro z hz w hw he
    subst w
    obtain ⟨t,ht,mz⟩ := mem_flatten.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_map.mp ht
    have r := cycle_reach (S.triple_cycle hx) hz (show x ∈ G.triple x from mem_cons_self)
    have mx := r.mem (cycle_closed (S.triple_cycle (sl hy))) mz
    exact nx ((S.triple_one (sl hy) hx mx).symm ▸ hy)

theorem fans_cycles : Cycles S.step a S.fans := by
  refine ⟨S.ring.nd,?_,?_⟩
  · apply (perm_ext_iff_of_nodup S.fans_nd S.ring.nd).mpr
    intro y
    constructor
    · intro hy
      obtain ⟨t,ht,my⟩ := mem_flatten.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
      exact S.triple_sub hx my
    · intro hy
      obtain ⟨t,ht,e,_,_,z⟩ := S.ring.blocks S.here hy
      have m := S.mem.mpr ⟨ht,e⟩
      exact mem_flatten.mpr ⟨_, mem_map_of_mem (f := G.triple) m, by simpa [Drawing.triple] using z⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
    exact S.triple_cycle hx

theorem fans_score : R.score S.fans = S.cuts.length := by
  have e : S.fans.length = S.cuts.length := length_map _
  rw [← e, R.score_eq]
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
  exact ⟨rfl,fun _ h => S.ring.dark _ (S.triple_sub hx h)⟩

def hit (b : List D) := ∃ x ∈ S.cuts, G.mate x ∈ b

theorem hit_limit (h : A.flatten.Nodup) (t : ∀ b ∈ A, S.hit b) :
    A.length ≤ S.cuts.length := by
  have k : A.length ≤ (S.cuts.map G.mate).length := by
    apply touch_count h
    intro b hb
    obtain ⟨x,hx,mx⟩ := t _ hb
    exact ⟨_,mem_map_of_mem hx,mx⟩
  simpa using k

theorem untouched (h : Cycles G.f R.darts (a :: (A ++ B))) (free : ∀ b ∈ A, ¬S.hit b) :
    Cycles S.step A.flatten A := by
  have flat := h.tail.flat
  rw [flatten_append] at flat
  refine ⟨(nodup_append.mp flat).1,.rfl,?_⟩
  intro b hb
  have mb : b ∈ a :: (A ++ B) := mem_cons_of_mem _ (mem_append_left _ hb)
  have path := h.cycle _ mb
  apply cycle_congr path
  intro z hz
  have hz' := h.sub mb hz
  have m := cycle_closed path hz
  symm
  apply S.step_free hz'
  · exact fun k => h.disjoint (S.sub k) (mem_flatten.mpr ⟨_,mem_append_left _ hb,m⟩)
  · intro k
    apply free _ hb
    exact ⟨_,k,by rw [G.reverse _ (G.f_mem hz')]; exact m⟩

theorem reverse_hit (h : Cycles G.f R.darts (a :: (A ++ B))) (free : ∀ b ∈ A, ¬S.hit b)
    (hx : x ∈ S.cuts) : ∃ b ∈ B, G.mate x ∈ b := by
  obtain ⟨b,hb,k⟩ := h.locate (G.inside (S.dart hx))
  rcases mem_cons.mp hb with rfl | hb
  · exact False.elim (S.ring.mate_out (S.sub hx) k)
  rcases mem_append.mp hb with hb | hb
  · exact False.elim (free _ hb ⟨_,hx,k⟩)
  · exact ⟨_,hb,k⟩

theorem new_faces (h : Cycles G.f R.darts (a :: (A ++ B))) (free : ∀ b ∈ A, ¬S.hit b) :
    ∃ C, Cycles S.step R.darts ((S.fans ++ A) ++ C) ∧ 1 ≤ C.length := by
  have e : (a ++ A.flatten) ++ B.flatten ~ R.darts := by
    rw [append_assoc, ← flatten_append]
    exact h.cover
  have nd := nodup_append.mp (e.symm.nodup h.nodup)
  have pre := S.fans_cycles.append (S.untouched h free) nd.1
  have rest := On.rest (p := S.step) S.changed.full_on e.symm pre.on
  obtain ⟨C,t⟩ := rest.cycles nd.2.1
  refine ⟨C, (pre.append t (e.symm.nodup h.nodup)).cast e, ?_⟩
  obtain ⟨b,hb,k⟩ := S.reverse_hit h free S.root_mem
  obtain ⟨c,hc,_⟩ := t.locate (mem_flatten.mpr ⟨_,hb,k⟩)
  exact length_pos_of_mem hc

/-- Extremality forces an unmarked reverse triangle at every cut, and
the changed matching admits an equally extremal drawing. -/
theorem improve (best : G.Best) :
    ∃ H : Drawing R, H.mate = S.wire ∧ H.Best ∧
      ∀ x ∈ S.cuts, ∃ b ∈ G.faces, G.mate x ∈ b ∧ R.Tri b := by
  obtain ⟨U,perm,_⟩ := G.f_cycles.front S.ring.face
  let A := select (fun b => ¬ S.hit b) U
  let B := select S.hit U
  have split : U ~ A ++ B := (select_perm S.hit U).trans perm_append_comm
  have all := perm.trans (split.cons a)
  have h := G.f_cycles.reorder all
  have free : ∀ b ∈ A, ¬S.hit b := fun _ hb => (mem_select.mp hb).2
  have paid : ∀ b ∈ B, S.hit b := fun _ hb => (mem_select.mp hb).2
  have nd := h.tail.flat
  rw [flatten_append] at nd
  have limit := S.hit_limit (nodup_append.mp nd).2.1 paid
  obtain ⟨C,nf,pos⟩ := S.new_faces h free
  have count : G.faces.length ≤ ((S.fans ++ A) ++ C).length := by
    rw [all.length_eq]
    simp only [length_cons,length_append,fans,length_map]
    omega
  have hi := G.positive
  let H : Drawing R := ⟨S.changed,_,nf,by omega⟩
  have old : R.score G.faces = R.score A + R.score B := by
    have no : ¬ R.Tri a := fun k => by have := S.ring.long; have := k.1; omega
    rw [R.score_perm all]
    unfold Layout.score
    rw [select_no no,select_append,length_append]
  have new : R.score H.faces = S.cuts.length + R.score A + R.score C := by
    change R.score ((S.fans ++ A) ++ C) = _
    rw [R.score_append,R.score_append,S.fans_score]
  have win := best H
  have cap := R.score_le B
  have eq : R.score H.faces = R.score G.faces := by omega
  have perfect := (R.score_eq B).mp (by omega)
  refine ⟨H,rfl,fun K => by rw [eq]; exact best K,?_⟩
  intro x hx
  obtain ⟨b,hb,mx⟩ := S.reverse_hit h free hx
  exact ⟨b,all.symm.subset (mem_cons_of_mem _ (mem_append_right _ hb)),mx,perfect _ hb⟩

end Switch

theorem Ring.opposite (h : Ring G a) (best : G.Best) (hx : x ∈ a) :
    ∃ b ∈ G.faces, G.mate x ∈ b ∧ R.Tri b := by
  let S : Switch G a := ⟨h,x,hx⟩
  obtain ⟨_,_,_,k⟩ := S.improve best
  exact k x S.root_mem

end Negami.Darts
