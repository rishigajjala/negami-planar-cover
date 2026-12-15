import SectionBlock

/-!
The replacement interval consists of the outgoing darts to pending
vertices. Its order uses their heights at the next event.
-/

namespace Negami.Graph.SectionDrawing

open List

variable {V Y : Type} {G : Graph V} (S : G.SectionDrawing Y)

structure Outgoing (x : V) (xs : List V) (outs : List G.Dart) : Prop where
  nd : outs.Nodup
  mem : ∀ d : G.Dart, d ∈ outs ↔ d.val.1 = x ∧ d.val.2 ∈ xs
  order : ∀ z zs, xs = z :: zs → outs.Pairwise (S.Below z)

private theorem enumerate (G : Graph V) (x : V) (xs : List V) :
    ∃ us : List G.Dart, ∀ d : G.Dart, d ∈ us ↔ d.val.1 = x ∧ d.val.2 ∈ xs := by
  classical
  let ys := xs.filter fun y => decide (G.adj x y)
  have a : ∀ y ∈ ys, G.adj x y := fun _ h => of_decide_eq_true (mem_filter.mp h).2
  let inc := fun y : {v // G.adj x v} => (⟨(x,y.val),y.property⟩ : G.Dart)
  refine ⟨(ys.attachWith (G.adj x) a).map inc,?_⟩
  intro d
  constructor
  · intro m
    obtain ⟨y,my,rfl⟩ := mem_map.mp m
    exact ⟨rfl,(mem_filter.mp ((mem_attachWith a y).mp my)).1⟩
  · rcases d with ⟨⟨u,v⟩,e⟩
    change u = x ∧ v ∈ xs → _
    rintro ⟨rfl,m⟩
    exact mem_map.mpr ⟨⟨v,e⟩,(mem_attachWith _ _).mpr (mem_filter.mpr ⟨m,decide_eq_true e⟩),rfl⟩

theorem get_out (x : V) (xs : List V) : ∃ us, S.Outgoing x xs us := by
  cases xs with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons z zs =>
    obtain ⟨us,h⟩ := enumerate G x (z :: zs)
    obtain ⟨vs,nd,same,ord⟩ := S.height_order z us
    refine ⟨vs,nd,fun d => (same d).trans (h d),?_⟩
    intro y ys e
    cases e
    exact ord

variable {S} {x : V} {xs : List V} {ds left ins outs right : List G.Dart} {d : G.Dart}

theorem Block.here (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds) (o : S.Outgoing x xs outs)
    (d : G.Dart) : d.val.1 = x ↔ d ∈ ins.map G.flip ++ outs := by
  rw [mem_append,o.mem]
  constructor
  · intro e
    by_cases h : d.val.2 ∈ xs
    · exact .inr ⟨e,h⟩
    apply Or.inl
    refine mem_map.mpr ⟨G.flip d,(b.incoming p a).mpr ⟨?_,e⟩,G.flip_flip _⟩
    intro m
    rcases mem_cons.mp m with f|m
    · have edge := d.property
      change d.val.2 = x at f
      rw [e,f] at edge
      exact G.loopless _ edge
    · exact h m
  · rintro (m|h)
    · obtain ⟨e,he,rfl⟩ := mem_map.mp m
      exact ((b.incoming p a).mp he).2
    · exact h.1

theorem Block.incident_nd (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds) (o : S.Outgoing x xs outs) :
    (ins.map G.flip ++ outs).Nodup := by
  have nd := a.nd
  rw [b.cut,nodup_append,nodup_append] at nd
  refine nodup_append.mpr ⟨Darts.nodup_map nd.1.2.1 (fun _ _ _ _ h => congrArg G.flip h),o.nd,?_⟩
  intro d md e me eq
  subst e
  obtain ⟨d,hd,rfl⟩ := mem_map.mp md
  exact ((b.incoming p a).mp hd).1 (mem_cons_of_mem _ ((o.mem _).mp me).2)

theorem Block.changed_mem (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds) (o : S.Outgoing x xs outs)
    (d : G.Dart) : d ∈ left ++ outs ++ right ↔ d.val.1 ∉ xs ∧ d.val.2 ∈ xs := by
  have h := b.surviving (d := d) p a
  rw [mem_append,mem_append,or_assoc,or_comm (a := d ∈ outs),← or_assoc,h,o.mem]
  constructor
  · rintro (⟨m,k⟩|⟨m,k⟩)
    · exact ⟨fun n => m (mem_cons_of_mem _ n),k⟩
    · exact ⟨m.symm ▸ p.new,k⟩
  · rintro ⟨m,k⟩
    by_cases e : d.val.1 = x
    · exact .inr ⟨e,k⟩
    · exact .inl ⟨fun n => m ((mem_cons.mp n).resolve_left e),k⟩

theorem Block.changed_nd (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds) (o : S.Outgoing x xs outs) :
    (left ++ outs ++ right).Nodup := by
  have nd := a.nd
  rw [b.cut,nodup_append,nodup_append] at nd
  have disj {d : G.Dart} (old : d ∈ left ∨ d ∈ right) (new : d ∈ outs) : False :=
    ((b.surviving p a).mp old).1 (mem_cons.mpr (.inl ((o.mem d).mp new).1))
  rw [nodup_append,nodup_append]
  refine ⟨⟨nd.1.1,o.nd,?_⟩,nd.2.1,?_⟩
  · rintro d md e me rfl
    exact disj (.inl md) me
  · rintro d md e me rfl
    rcases mem_append.mp md with l|n
    · exact nd.2.2 _ (mem_append_left _ l) _ me rfl
    exact disj (.inr me) n

end Negami.Graph.SectionDrawing
