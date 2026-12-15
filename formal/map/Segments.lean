import Rotations

/-!
Restoring the actual peripheral sectors. A visible corner inherits the
prefix of its starting port, followed by the intervening marked sites
and then the suffix at the port where it ends.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

theorem pre_path (a : Slot D) (g : a ∈ H.slots) :
    Chain H.f (H.start a) (H.pre a) (H.arrive (H.rotate a)) := by
  cases a with
  | v d =>
    have w := (H.keep_data ((H.kept_mem _).mp g)).1
    apply Chain.cons
    cases c : H.dark (H.r d) <;> simp [arrive,rotate,c,f,w] <;> exact .nil _
  | p x =>
    have m := (H.exposed_data ((H.patch_mem _).mp g)).2
    cases c : H.dark (H.r x) <;> simp [start,pre,rotate,arrive,c,m]
    · exact .nil _
    · exact .cons (by rw [H.fs]; exact .nil _)

theorem post_path (a : Slot D) (g : a ∈ H.slots) :
    Chain H.f (H.arrive a) (H.post a) (H.start (H.cross a)) := by
  cases a with
  | v d =>
    obtain ⟨w,_,_⟩ := H.keep_data ((H.kept_mem _).mp g)
    cases c : H.dark (H.s d) with
    | true =>
      simp [arrive,post,start,cross,c,w]
      exact .nil _
    | false =>
      have e := (H.bare_enter (H.spare_mate (x := d) ⟨w,c⟩)).2.2.1
      simp only [arrive,post,cross,c,Bool.false_eq_true,↓reduceIte,e]
      exact .nil _
  | p x =>
    obtain ⟨a,b⟩ := H.began ((H.patch_mem _).mp g)
    cases c : H.dark (H.r x) with
    | true =>
      cases d : H.dark (H.r (H.r x)) with
      | false =>
        have e := (H.bare_enter (H.spare_mate (x := H.s x) ⟨b,by rwa [H.ss]⟩)).2.2.1
        simp [arrive,post,finish,cross,c,d,e]
        exact .cons (.nil _)
      | true =>
        simp [arrive,post,finish,cross,c,d,start]
        exact .nil _
    | false =>
      cases d : H.dark (H.r (H.r x)) with
      | false =>
        simp [arrive,post,finish,cross,c,d,start]
        exact .nil _
      | true =>
        simp [arrive,post,finish,cross,c,d,start,H.rrr,b]
        exact .cons (.nil _)

theorem raw_path (a : Slot D) (g : a ∈ H.slots) :
    Chain (H.M.mate ∘ H.M.rot) (H.start a) (H.segment a)
      (H.start (H.cross (H.rotate a))) :=
  (H.pre_path a g).append (H.post_path _ (H.ptr_rot _ g).1)

theorem hidden (a : Slot D) (g : H.showSlot a = false) : (H.base a).port = .l := by
  cases a with
  | v => contradiction
  | p x =>
    simp only [showSlot,Bool.not_eq_false',Bool.and_eq_true] at g
    obtain ⟨c,d⟩ := g
    simp [base,c,d]

theorem progress (a : Slot D) (_g : a ∈ H.slots) (e : H.segment a = []) :
    H.segment (H.cross (H.rotate a)) ≠ [] := by
  have k : H.post (H.rotate a) = [] := (append_eq_nil_iff.mp e).2
  cases a with
  | v => simp [segment,pre] at e
  | p x =>
    let y := H.exposed x
    change H.post (.p y) = [] at k
    change H.segment (H.cross (.p y)) ≠ []
    cases z : H.dark (H.r y) <;> cases w : H.dark (H.r (H.r y)) <;>
      simp [post,segment,cross,pre,z,w] at k ⊢

def initial (b : Item) : Trace :=
  (if b.port = .s then [(b.site,!b.bit)] else []) ++ b.gap

def terminal (b : Item) : Trace :=
  if b.port = .s ∨ b.port = .d then [(b.site,b.bit)] else []

theorem pre_label (a : Slot D) (g : a ∈ H.slots) :
    (H.pre a).map (tags H) = initial (H.base a) := by
  cases a with
  | v d =>
    cases c : H.dark (H.s d) <;> simp [pre,base,tags,initial,c,pair,single]
  | p x =>
    obtain ⟨a,b⟩ := H.began ((H.patch_mem _).mp g)
    cases c : H.dark (H.r x) with
    | false =>
      simp [pre,base,initial,c,tip,dots]
      split <;> simp
    | true =>
      have m := H.single_mark x
      cases d : H.dark (H.r (H.r x)) with
      | true =>
        have z : H.mark (H.s x) = true := by
          simpa [H.no_spoke a,H.no_spoke c,H.no_spoke d] using H.marked_near x
        simp [pre,base,tags,initial,c,d,z]
      | false =>
        cases u : H.mark (H.r (H.r x)) <;> cases v : H.mark (H.s x) <;>
          simp [pre,base,initial,c,d,shoulder,tags,H.no_spoke a,H.no_spoke c,u,v,dots] at m ⊢

theorem post_label (a : Slot D) :
    (H.post a).map (tags H) = terminal (H.base a) := by
  cases a with
  | v d =>
    cases c : H.dark (H.s d) <;> simp [post,base,terminal,c,pair,single]
  | p x =>
    cases c : H.dark (H.r x) <;> cases d : H.dark (H.r (H.r x)) <;>
      cases m : H.mark (H.r x) <;>
      simp [base,post,c,d,terminal,tags,tip,shoulder,style,m]

theorem raw_label (a : Slot D) (g : a ∈ H.slots) :
    (H.segment a).map (tags H) = emitted (H.base a) (H.base (H.rotate a)) := by
  rw [segment,map_append,H.pre_label _ g,H.post_label]
  rfl

end Negami.Peripheral
