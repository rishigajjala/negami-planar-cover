import Accounting

/-!
A surviving quadrangle has a bare incidence. A surviving face
without a bare incidence uses only paired tips. These alternatives
complete the boundary conditions for the compressed map.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

theorem survivor_order :
    H.slots.flatMap H.segment ~ (H.M.outer :: H.interior).flatten := by
  have p : H.M.ports ~ H.M.faces.flatten := H.M.atFaces.symm
  suffices aux : ∀ us : List (List D), us ⊆ H.M.faces →
      us.flatten.filter H.ordinary = (us.filter H.white).flatten by
    have t := aux H.M.faces (fun _ h => h)
    have e : H.M.faces.filter H.white = H.M.outer :: H.interior := by
      simp [Incidence.faces,H.outer_white,interior]
    rw [e] at t
    exact H.segment_partition.trans ((p.filter _).trans (Perm.of_eq t))
  intro us sub
  induction us with
  | nil => rfl
  | cons u us ih =>
    have g (x : D) (hx : x ∈ u) : H.ordinary x = H.white u := by
      simp [ordinary,H.dark_of (sub mem_cons_self) hx]
    rw [flatten_cons,filter_append,ih (fun _ h => sub (mem_cons_of_mem _ h))]
    cases w : H.white u
    · have k : u.filter H.ordinary = [] :=
        filter_eq_nil_iff.mpr (fun _ hx => by simp [g _ hx,w])
      simp [k,w]
    · have k : u.filter H.ordinary = u := filter_eq_self.mpr (fun _ hx => (g _ hx).trans w)
      simp [k,w]

theorem survivor_nd : (H.M.outer :: H.interior).flatten.Nodup :=
  H.survivor_order.nodup
    (H.segment_partition.symm.nodup (H.M.once.sublist (filter_sublist ..)))

theorem post_dark (a : Slot D) (m : a ∈ H.slots) (x : D) (g : x ∈ H.post a) : H.dark (H.s x) = true := by
  cases a with
  | v => contradiction
  | p d =>
    cases b : H.dark (H.r d) <;> cases c : H.dark (H.r (H.r d)) <;> simp [post,b,c] at g
    · subst x
      rw [H.sr]
      exact (H.began ((H.patch_mem _).mp m)).1
    · subst x
      rwa [H.sr]

theorem bare_seen (a : Slot D) (m : a ∈ H.slots) (x : D) (g : x ∈ H.segment a)
    (b : H.dark (H.s x) = false) : bare (H.base a) := by
  rcases mem_append.mp g with pre | post
  · cases a with
    | v d =>
      simp [Peripheral.pre] at pre
      subst x
      simp [base,b,bare,single]
    | p d =>
      cases c : H.dark (H.r d) <;> simp [Peripheral.pre,c] at pre
      subst x
      rw [H.ss] at b
      simp [base,c,b,bare,shoulder]
  · have h := H.post_dark _ (H.ptr_rot _ m).1 _ post
    rw [b] at h
    contradiction

theorem vertex_step {d : D} (_m : Slot.v d ∈ H.rawMap.live) :
    H.tour.next (.v d) = H.rotate (.v d) := by
  apply Tour.Hop.next_eq (ds := [])
  refine Tour.here rfl ?_ rfl
  simp [tour,rotate,showSlot]

theorem nb_vertex {d : D} (m : Slot.v d ∈ H.rawMap.live) (e : ¬bare (H.base (.v d))) :
    bare (H.base (H.rawMap.next (.v d))) := by
  obtain ⟨w,alt,opt⟩ := H.keep_data ((H.kept_mem _).mp (mem_filter.mp m).1)
  cases k : H.dark (H.s d) with
  | false => simp [base,bare,single,k] at e
  | true =>
    have c := alt.resolve_right (by simp [k])
    have g : H.spare (H.r d) := ⟨c,by rwa [H.sr]⟩
    change bare (H.base (H.cross (H.tour.next _)))
    rw [H.vertex_step m]
    simpa [rotate,cross,c,w] using (H.bare_enter (H.spare_mate g)).2.2.2.1

theorem prev_patch {p : Slot D} {ds : List (Slot D)} {q : Slot D}
    (g : H.tour.Hop p ds q) (d : D) (e : p = .p d) : ∃ x, q = .p x := by
  have aux {a b : Slot D} {xs : List (Slot D)} (c : Chain H.rotate a xs b)
      (h : ∃ x, a = .p x) : ∃ x, b = .p x := by
    induction c with
    | nil => exact h
    | cons tail ih =>
      obtain ⟨y,rfl⟩ := h
      exact ih ⟨_,rfl⟩
  exact aux g.path ⟨d,e⟩

theorem patch_d {x y : D} (m : Slot.p x ∈ H.rawMap.live)
    (k : ¬bare (H.base (.p x))) (e : H.cross (.p x) = .p y) :
    (H.base (.p x)).port = .d ∧ (H.base (.p y)).port = .d := by
  have w : H.showSlot (.p x) = true := (mem_filter.mp m).2
  have ⟨a,b⟩ := H.began ((H.patch_mem _).mp (mem_filter.mp m).1)
  cases c : H.dark (H.r x) <;> cases d : H.dark (H.r (H.r x)) <;>
    simp [cross,base,bare,showSlot,c,d,shoulder] at k w e
  subst y
  cases i : H.mark (H.r x) <;> cases j : H.mark (H.s x) <;>
    simp [base,c,d,H.rrr,b,a,tip,style,i,j]

theorem only_tips (ok : H.rawMap.Valid H) {q : List (Slot D)}
    (sub : q ⊆ H.rawMap.live) (cy : Cycle H.rawMap.next q)
    (nb : ∀ p ∈ q, ¬bare (H.base p)) :
    ∀ p ∈ q, rim (H.base p) (H.base (H.tour.next p)) := by
  obtain ⟨_,n⟩ := ok.nodes
  have patch (p : Slot D) (m : p ∈ q) : ∃ x, p = .p x := by
    cases p with
    | p x => exact ⟨x,rfl⟩
    | v d => exact (nb _ (closed_in cy m) (H.nb_vertex (sub m) (nb _ m))).elim
  have pair (p : Slot D) (m : p ∈ q) :
      (H.base (H.rawMap.next p)).port = .d ∧ (H.base (H.tour.next p)).port = .d := by
    obtain ⟨a,pa⟩ := patch p m
    obtain ⟨y,e⟩ := H.prev_patch (n.hop _ (sub m)) a pa
    have mq := closed_in cy m
    obtain ⟨x,g⟩ := patch _ mq
    have eq : H.cross (.p x) = .p y := by
      rw [← g,← e]
      exact ok.opposite _ (mem_filter.mp (n.preserves _ (sub m))).1
    change H.tour.next p = .p y at e
    rw [e,g]
    rw [g] at mq
    exact H.patch_d (sub mq) (nb _ mq) eq
  intro p mp
  obtain ⟨a,h,e⟩ := pair_in cy mp
  exact ⟨e ▸ (pair _ h).1,(pair _ mp).2⟩

theorem short_face_bare (ok : H.rawMap.Valid H) {u : List D}
    (hu : u ∈ H.interior) (sz : u.length = 4) {q : List (Slot D)} (sub : q ⊆ H.rawMap.live)
    (t : turn (q.flatMap H.rawMap.piece) u) : ∃ p ∈ q, bare (H.base p) := by
  obtain ⟨_,n⟩ := ok.nodes
  obtain ⟨x,mx,e⟩ := H.interior_plain hu sz
  have w : H.dark x = false := by
    rw [H.dark_of (mem_cons_of_mem _ (mem_filter.mp hu).1) mx,(mem_filter.mp hu).2]
    rfl
  have b : H.dark (H.s x) = false := by
    cases g : H.dark (H.s x) with
    | false => rfl
    | true => exact (by simpa [e] using H.tri_of_right g (by rwa [H.rs]))
  obtain ⟨p,mp,m⟩ := mem_flatMap.mp (t.perm.symm.subset mx)
  obtain ⟨a,ma,h⟩ := mem_flatMap.mp m
  have before : bare (H.base a) := H.bare_seen _ (n.contains _ (sub mp) _ ma) x h b
  rcases mem_cons.mp ma with rfl|ma
  · exact ⟨_,mp,before⟩
  have dead := H.hidden _ ((n.hop _ (sub mp)).hidden _ ma)
  simp [bare,dead] at before

theorem survivors (ok : H.rawMap.Valid H) : Survives H.rawMap H H.interior := by
  refine ⟨fun _ h => (mem_filter.mp h).1,H.survivor_order,H.survivor_nd,
    fun _ m => H.interior_long m,H.slot_total,H.progress,?_⟩
  intro u m q sub cy t _
  by_cases e : ∃ p ∈ q, bare (H.base p)
  · exact .inl e
  have ge := H.interior_long m
  have ne : u.length ≠ 4 := fun sz => e (H.short_face_bare ok m sz sub t)
  exact .inr ⟨H.only_tips ok sub cy (fun a ha h => e ⟨a,ha,h⟩),by omega⟩

/-- At this stage the sole remaining assertion concerns individual
rotation cycles. The link, facial and global counting conditions have
already been discharged. -/
theorem from_rows (rows : ∀ v : List (Slot D), v ⊆ H.slots → v.Nodup →
    Cycle H.rotate v → Local H.tour H.unit v) :
    ∃ (P : Type) (M : Incidence P) (item : P → Item), Model M item := by
  have ok : H.rawMap.Valid H := {
    distinct := H.slots_nd
    rotation := H.slots_perm
    preserved := fun a m => (H.crossing _ m).1
    opposite := fun a m => (H.crossing _ m).2.1
    dummy := fun a m => (H.crossing _ m).2.2.1
    compatible := fun a m => (H.crossing a (mem_filter.mp m).1).2.2.2 (mem_filter.mp m).2
    inactive := fun _ _ e => H.hidden _ e
    path := H.raw_path
    raw := H.raw_label
    rows := rows
  }
  exact contract ok (H.survivors ok)

end Negami.Peripheral
