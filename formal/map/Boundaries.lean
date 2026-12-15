import Contraction

/-!
Transfer marks, labels and cyclic order to the new face walks.
A surviving face of positive old length still has a visible incidence.
-/

namespace Negami.Compression

open List Weights Physical Words

variable {A D : Type}

def tags (H : Peripheral D) (d : D) : Letter × Bool := (H.label d,H.mark d)

theorem marks_tags (H : Peripheral D) (xs : List D) :
    marked (xs.map (tags H)) = (xs.filter H.mark).map H.label := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : H.mark x <;> simpa [marked,tags,e] using ih

theorem labels_tags (H : Peripheral D) (xs : List D) :
    (xs.map (tags H)).map Prod.fst = xs.map H.label := by
  rw [map_map]; rfl

def FaceTest (r : A → A) (item : A → Item) (q : List A) : Prop :=
  let t := q.flatMap fun a => emitted (item a) (item (r a))
  (∃ marks : List (Nat × Letter), marked t = marks.map Prod.snd ∧
    Stars Prod.fst Prod.snd marks ∧ Noncrossing Prod.fst marks) ∧
  (marked t = [] → Ordinary.Window (t.map Prod.fst) ∧
    ((∃ a ∈ q, bare (item a)) ∨ ((∀ a ∈ q, rim (item a) (item (r a))) ∧ 5 ≤ t.length)))

/-- The cyclic order inherited from an old bounded face. -/
theorem repartition {H : Peripheral D} {u v : List D}
    (m : u ∈ H.M.bounded) (t : turn v u) :
    ∃ stars : List (Nat × Letter), (v.filter H.mark).map H.label = stars.map Prod.snd ∧
      Stars Prod.fst Prod.snd stars ∧ Noncrossing Prod.fst stars := by
  obtain ⟨xs,e,st,nc⟩ := H.partition _ m
  obtain ⟨r,s,h,g⟩ := (t.filter H.mark).map H.label
  have k : xs.map Prod.snd = s ++ r := e.symm.trans g
  let a := xs.take s.length
  let b := xs.drop s.length
  have ha : a.map Prod.snd = s := by simp [a,k]
  have hb : b.map Prod.snd = r := by simp [b,k]
  have split : xs = a ++ b := (take_append_drop _ _).symm
  rw [split] at st nc
  exact ⟨b ++ a,by rw [map_append,ha,hb,h],st.perm perm_append_comm,nc.rotate⟩

/-- A list of surviving old faces, in its inherited order. -/
structure Survives (R : Raw A D) (H : Peripheral D) (us : List (List D)) : Prop where
  old : us ⊆ H.M.bounded
  once : R.ports.flatMap R.segment ~ (H.M.outer :: us).flatten
  distinct : (H.M.outer :: us).flatten.Nodup
  long : ∀ u ∈ us, 4 ≤ u.length
  mass : total R.unit R.ports = 12 * ((us.length : Int) - 1)
  progress : ∀ a ∈ R.ports, R.segment a = [] → R.segment (R.mate (R.T.rot a)) ≠ []
  plain : ∀ u ∈ us, ∀ q : List A, q ⊆ R.live → Cycle R.next q →
    turn (q.flatMap R.piece) u → u.filter H.mark = [] →
    (∃ a ∈ q, bare (R.T.base a)) ∨ ((∀ a ∈ q, rim (R.T.base a) (R.T.base (R.T.next a))) ∧
      5 ≤ u.length)

variable {R : Raw A D} {H : Peripheral D} {us : List (List D)} {ns : List (List A)}
    {q : List A}

theorem Survives.nonempty (s : Survives R H us) (ok : R.Valid H) (n : R.Nodes ns)
    (sub : q ⊆ R.live) (cy : Cycle R.next q) : q.flatMap R.piece ≠ [] := by
  intro empty
  have none := flatMap_eq_nil_iff.mp empty
  have nil (a : A) (m : a ∈ q) : ∀ b ∈ R.T.chunk a, R.segment b = [] :=
    flatMap_eq_nil_iff.mp (none a m)
  obtain ⟨a,m⟩ := exists_mem_of_ne_nil q cy.nonempty
  have step := s.progress a (mem_filter.mp (sub m)).1 (nil a m a mem_cons_self)
  have g := n.hop _ (sub m)
  have h := g.path
  have inactive := g.hidden
  cases h with
  | cons tail =>
    have next : R.mate (R.T.rot a) = R.next a ∨ R.mate (R.T.rot a) ∈ R.T.chunk a := by
      cases z : (R.T.run a).1 with
      | nil =>
        rw [z] at tail
        have e : R.T.rot a = R.T.next a := by simpa using tail.shift
        exact .inl (congrArg R.mate e)
      | cons x xs =>
        rw [z] at tail
        have e := chain_head tail
        have mem : R.T.rot a ∈ (R.T.run a).1 := by rw [e,z]; exact mem_cons_self
        have point := n.contains _ (sub m) _ (mem_cons_of_mem _ mem)
        rw [(ok.dummy _ point).mp (inactive _ mem)]
        exact .inr (mem_cons_of_mem _ mem)
    rcases next with e | e
    · rw [e] at step
      exact step (nil _ (closed_in cy m) _ mem_cons_self)
    · exact step (nil a m _ e)

theorem Survives.face (s : Survives R H us) (ok : R.Valid H) (n : R.Nodes ns)
    {u : List D} (m : u ∈ us) (sub : q ⊆ R.live) (cy : Cycle R.next q)
    (t : turn (q.flatMap R.piece) u) : FaceTest R.T.next R.T.item q := by
  have e : (q.flatMap fun a => emitted (R.T.item a) (R.T.item (R.T.next a))) =
      (q.flatMap R.piece).map (tags H) := by
    rw [map_flatMap]
    rw [flatMap_def,flatMap_def]
    exact congrArg List.flatten (map_congr_left (fun a ha => (ok.piece_word n a (sub ha)).symm))
  unfold FaceTest
  dsimp only
  rw [e,marks_tags,labels_tags,length_map,t.perm.length_eq]
  refine ⟨repartition (s.old m) t,?_⟩
  intro empty
  have un : u.filter H.mark = [] := by
    have l := (t.filter H.mark).perm.length_eq
    rw [map_eq_nil_iff] at empty
    exact length_eq_zero_iff.mp (by simpa [empty] using l.symm)
  have p := s.plain _ m _ sub cy t un
  have size := s.long _ m
  exact ⟨(t.map H.label).window (H.window _ (s.old m) un size),p⟩

end Negami.Compression

namespace Negami.Compression

open List Weights Physical Words

structure Faces {A D : Type} (R : Raw A D) (outer : List A)
    (fs : List (List A)) : Prop where
  once : (outer :: fs).flatten ~ R.live
  closed : ∀ q ∈ outer :: fs, Cycle R.next q
  test : ∀ q ∈ fs, FaceTest R.T.next R.T.item q
  mass : total R.unit R.ports = 12 * ((fs.length : Int) - 1)

variable {A D : Type} {R : Raw A D} {H : Peripheral D} {us : List (List D)}
    {ns : List (List A)}

theorem Survives.faces (s : Survives R H us) (ok : R.Valid H) (n : R.Nodes ns) :
    ∃ outer fs, Faces R outer fs := by
  obtain ⟨cs,p,closed⟩ := partition_cycles ok.nd (ok.perm n)
  have cover : (cs.map (·.flatMap R.piece)).flatten ~ (H.M.outer :: us).flatten := by
    rw [← flatMap_flatten]
    exact ((p.flatMap_right _).trans n.expand).trans s.once
  have sub (q) (m : q ∈ cs) : q ⊆ R.live :=
    fun _ h => p.subset (mem_flatten.mpr ⟨_,m,h⟩)
  have left (q) (m : q ∈ cs) : Cycle (H.M.mate ∘ H.M.rot) (q.flatMap R.piece) :=
    expand_cycle (start := R.entry) (closed _ m) (s.nonempty ok n (sub _ m) (closed _ m))
      (fun _ hx => ok.piece_path n _ (sub _ m hx))
  have right (u) (hu : u ∈ H.M.outer :: us) : Cycle (H.M.mate ∘ H.M.rot) u := by
    rcases mem_cons.mp hu with rfl | h
    · exact H.M.boundaries _ mem_cons_self
    · exact H.M.boundaries _ (mem_cons_of_mem _ (s.old h))
  obtain ⟨ds,perm,matchup⟩ := align cover s.distinct left right
  cases matchup with
  | @cons outer _ fs _ first inner =>
    refine ⟨outer,fs,perm.flatten.trans p,
      fun _ h => closed _ (perm.subset h),?_,by rw [inner.length]; exact s.mass⟩
    have aux {xs : List (List A)} {ys : List (List D)}
        (r : Matches (fun q u => turn (q.flatMap R.piece) u) xs ys) :
        ∀ q ∈ xs, ∃ u ∈ ys, turn (q.flatMap R.piece) u := by
      induction r with
      | nil => simp
      | cons h _ ih =>
        intro q mq
        rcases mem_cons.mp mq with rfl | mq
        · exact ⟨_,mem_cons_self,h⟩
        obtain ⟨u,mu,t⟩ := ih _ mq
        exact ⟨u,mem_cons_of_mem _ mu,t⟩
    intro q mq
    obtain ⟨u,mu,t⟩ := aux inner q mq
    have m := perm.subset (mem_cons_of_mem outer mq)
    exact s.face ok n mu (sub _ m) (closed _ m) t

end Negami.Compression
