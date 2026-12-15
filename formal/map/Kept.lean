import Parts

/-!
A row at a retained site is the original rotation with at most
one pair of consecutive rays grouped at a tip. Root the rotation
just after its marked sector.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} {H : Peripheral D}

structure Row (H : Peripheral D) (q : List (Slot D)) : Prop where
  inside : q ⊆ H.slots
  distinct : q.Nodup
  closed : Cycle H.rotate q

namespace Row

variable {q : List (Slot D)} (v : Row H q)

include v

theorem next {p} (m : p ∈ q) : H.rotate p ∈ q := closed_in v.closed m

theorem prev {p} (m : p ∈ q) : H.reverse p ∈ q := by
  obtain ⟨a,ma,e⟩ := pair_in v.closed m
  rw [← e,(H.ptr_rot a (v.inside ma)).2]
  exact ma

theorem limit {a : D} (m : Slot.p a ∈ q) : H.begins a = true :=
  (H.patch_mem a).mp (v.inside m)

theorem side {a : D} (m : Slot.p a ∈ q) : Slot.p (H.exposed a) ∈ q := v.next m
theorem back {a : D} (m : Slot.p a ∈ q) : Slot.p (H.m (H.finish a)) ∈ q := v.prev m

theorem retained {d : D} (m : Slot.v d ∈ q) : H.keep d = true :=
  (H.kept_mem d).mp (v.inside m)

theorem lift_kept {d : D} {u : List D} (m : Slot.v d ∈ q) (du : d ∈ u)
    (nd : u.Nodup) (c : Cycle H.rotate (u.map Slot.v))
    (disk : ValidDisk (u.map fun y => H.base (.v y)))
    (cost : total H.unit (u.map Slot.v) = 6 * ((u.length : Int) - 2)) :
    Local H.tour H.unit q := by
  have e : ∀ y : D, H.tour.item (.v y) = H.base (.v y) := by
    intro y
    have g : H.tour.Hop (.v y) [] (H.rotate (.v y)) :=
      Tour.here rfl (by simp [tour,rotate,showSlot]) rfl
    rw [g.item_eq,Tour.withGap]
    simp [tour]
  have nd' : (u.map (Slot.v (D := D))).Nodup := nd_map (j := H.owner) nd (by intros; rfl)
  have t := same_cycle v.closed c v.distinct nd' m (mem_map_of_mem du)
  have f : (u.map Slot.v).filter H.tour.live = u.map Slot.v := by
    apply filter_eq_self.mpr
    intro x mx
    obtain ⟨a,_,rfl⟩ := mem_map.mp mx
    rfl
  apply Local.turn _ t
  constructor
  · rw [f,map_map]
    simpa only [Function.comp_def,e] using disk
  · rw [f,length_map,cost]

end Row

theorem mark_rotation {v : List D} (h : v ∈ H.M.nodes) :
    ∃ x, turn v [x,H.r x,H.r (H.r x),H.s x] ∧ H.mark x = true ∧
      H.mark (H.r x) = false ∧ H.mark (H.r (H.r x)) = false ∧ H.mark (H.s x) = false := by
  obtain ⟨x,mx⟩ := exists_mem_of_ne_nil (v.filter H.mark)
    (by intro e; have h := H.one _ h; simp [e] at h)
  obtain ⟨hx,mark⟩ := mem_filter.mp mx
  refine ⟨x,(H.node_four h hx).1,mark,?_⟩
  have g := H.single_mark x
  cases a : H.mark (H.r x) <;> cases b : H.mark (H.r (H.r x)) <;> cases c : H.mark (H.s x) <;>
    simp [mark,a,b,c] at g ⊢

theorem cycle3 {A : Type} {f : A → A} {a b c : A}
    (x : f a = b) (y : f b = c) (z : f c = a) :
    Cycle f [a,b,c] := by
  subst b c
  exact ⟨by simp,_,.cons (.cons (.cons (by rw [z]; exact .nil _)))⟩

theorem cycle4 {A : Type} {f : A → A} {a b c d : A}
    (x : f a = b) (y : f b = c) (z : f c = d) (t : f d = a) :
    Cycle f [a,b,c,d] := by
  subst b c d
  exact ⟨by simp,_,.cons (.cons (.cons (.cons (by rw [t]; exact .nil _))))⟩

theorem kept_row {q : List (Slot D)} (v : Row H q) {d : D} (m : Slot.v d ∈ q) :
    Local H.tour H.unit q := by
  obtain ⟨u,hu,hd⟩ := H.vertices d
  obtain ⟨x,t,mark,j,k,l⟩ := mark_rotation hu
  have md := t.perm.subset hd
  have nd := t.perm.nodup (nodup_block H.vnd hu)
  have opts := v.retained m
  have a := H.not_dark mark
  have near (y : D) (w : H.dark (H.s y) = false) (e : H.dark y = true) :
      axis (H.nbr y) ≠ axis (H.nbr (H.r y)) := (H.tri_labels (H.tri_of_left e w)).2.1
  have f : Four (H.label x) (H.nbr (H.r x)) (H.nbr (H.r (H.r x)))
      (H.nbr (H.s x)) (H.nbr x) := by
    simpa only [H.rrr,H.rs,H.sr,H.lab_r] using H.four (H.r x)
  have nd' : [H.r x,H.r (H.r x),H.s x,x].Nodup :=
    (show [x,H.r x,H.r (H.r x),H.s x] ~ [H.r x,H.r (H.r x),H.s x,x] from
      perm_append_comm (l₁ := [x])).nodup nd
  have mask : (H.dark (H.r x) = false ∧ H.dark (H.r (H.r x)) = false) ∨
      (H.dark (H.r x) = false ∧ H.dark (H.s x) = false) ∨
      (H.dark (H.r (H.r x)) = false ∧ H.dark (H.s x) = false) := by
    have g := md
    simp only [mem_cons,not_mem_nil,or_false] at g
    rcases g with e|e|e|e <;> rw [e] at opts <;>
      simp [keep,H.rrr,a] at opts <;> grind
  have normal : H.dark d = false := (H.keep_data opts).1
  simp only [mem_cons,not_mem_nil,or_false] at md
  cases b : H.dark (H.r x) <;> cases c : H.dark (H.r (H.r x)) <;>
    cases e : H.dark (H.s x) <;> simp [b,c,e] at mask
  · apply v.lift_kept (u := [H.r x,H.r (H.r x),H.s x,x]) m _ nd'
    · apply cycle4 <;> simp [rotate,H.rrr,a,b,c,e]
    · apply ValidDisk.retained4 f
      simp [base,a,b,c,e,j,k,l,mark,kept4]
      exact turn.refl _
    · simp [unit,total,H.rrr,a,b,c,e]
    · simp; grind
  · have z : H.dark (H.s x) = true := e
    have sep := near (H.s x) (by rwa [H.ss]) z
    rw [H.rs] at sep
    have n : [H.r x,H.r (H.r x),x].Nodup := by simp at nd' ⊢; grind
    apply v.lift_kept (u := [H.r x,H.r (H.r x),x]) m _ n
    · apply cycle3 <;> simp [rotate,H.rrr,b,c,e]
    · apply ValidDisk.retained3 (j := 2) f sep
      simp [base,a,b,e,j,k,mark,kept3]
      exact turn.refl _
    · simp [unit,total,H.rrr,a,b,c,e]
    · simp; grind
  · have sep := near (H.r (H.r x)) (by rwa [H.sr]) c
    have n : [H.r x,H.s x,x].Nodup := by simp at nd' ⊢; grind
    apply v.lift_kept (u := [H.r x,H.s x,x]) m _ n
    · apply cycle3 <;> simp [rotate,H.rrr,a,b,c]
    · apply ValidDisk.retained3 (j := 1) f sep
      simp [base,a,c,e,j,l,mark,kept3]
      exact turn.refl _
    · simp [unit,total,H.rrr,a,b,c,e]
    · simp; grind
  · have sep := near (H.r x) (by rwa [H.sr]) b
    have n : [H.r (H.r x),H.s x,x].Nodup := by simp at nd' ⊢; grind
    apply v.lift_kept (u := [H.r (H.r x),H.s x,x]) m _ n
    · apply cycle3 <;> simp [rotate,H.rrr,a,b,e]
    · apply ValidDisk.retained3 (j := 0) f sep
      simp [base,b,c,e,k,l,mark,kept3]
      exact turn.refl _
    · simp [unit,total,H.rrr,a,b,c,e]
    · simp; grind

end Negami.Peripheral
