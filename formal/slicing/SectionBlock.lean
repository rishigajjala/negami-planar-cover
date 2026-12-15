import SectionOrder

/-!
At an event x, the darts whose heights equal the vertex height
are precisely the incoming darts. They form an interval, possibly
empty, in the active order.
-/

namespace Negami.Graph.SectionDrawing

open List

variable {V Y : Type} {G : Graph V} (S : G.SectionDrawing Y)

/-- The cut separates the processed vertices from the pending list.
The order is tested at the first pending vertex, if there is one. -/
structure Active (xs : List V) (ds : List G.Dart) : Prop where
  nd : ds.Nodup
  mem : ∀ d : G.Dart, d ∈ ds ↔ d.val.1 ∉ xs ∧ d.val.2 ∈ xs
  order : ∀ x zs, xs = x :: zs → ds.Pairwise (S.Below x)

structure Block (x : V) (ds left ins right : List G.Dart) : Prop where
  cut : ds = left ++ ins ++ right
  low : ∀ d ∈ left, S.ylt (S.h d x) (S.y x)
  level : ∀ d ∈ ins, S.h d x = S.y x
  high : ∀ d ∈ right, S.ylt (S.y x) (S.h d x)

variable {S} {x : V} {xs : List V} {ds left ins right : List G.Dart} {d : G.Dart}

theorem split_block (h : ds.Pairwise (S.Below x)) :
    ∃ left ins right, S.Block x ds left ins right := by
  induction ds with
  | nil => exact ⟨[],[],[],rfl,by simp,by simp,by simp⟩
  | cons d ds ih =>
    obtain ⟨first,rest⟩ := pairwise_cons.mp h
    obtain ⟨l,i,r,eq,lo,level,hi⟩ := ih rest
    rcases S.y_total (S.h d x) (S.y x) with e|e|e
    · have none : l = [] := by
        apply eq_nil_iff_forall_not_mem.mpr
        intro b m
        have bd : ¬ S.ylt (S.h b x) (S.h d x) := first b
          (eq ▸ mem_append_left _ (mem_append_left _ m))
        exact bd (e.symm ▸ lo b m)
      subst l
      refine ⟨[],d :: i,r,by simp [eq],by simp,?_,hi⟩
      intro b m
      rcases mem_cons.mp m with rfl|m
      · exact e
      · exact level b m
    · refine ⟨d :: l,i,r,by rw [eq];rfl,?_,level,hi⟩
      intro b m
      rcases mem_cons.mp m with rfl|m
      · exact e
      · exact lo b m
    · refine ⟨[],[],d :: ds,rfl,by simp,by simp,?_⟩
      intro b m
      rcases mem_cons.mp m with rfl|m
      · exact e
      · have ne : S.y x ≠ S.h b x := fun k => first b m (k ▸ e)
        exact S.lt_of_below (fun k => first b m (S.y_trans _ _ _ k e)) ne

theorem Active.split (a : S.Active (x :: xs) ds) :
    ∃ left ins right, S.Block x ds left ins right := split_block (a.order _ _ rfl)

theorem Block.members (b : S.Block x ds left ins right) :
    d ∈ ds ↔ (d ∈ left ∨ d ∈ ins) ∨ d ∈ right := by rw [b.cut,mem_append,mem_append]

theorem Block.middle (b : S.Block x ds left ins right) :
    d ∈ ins ↔ d ∈ ds ∧ S.h d x = S.y x := by
  refine ⟨fun m => ⟨b.members.mpr (.inl (.inr m)),b.level _ m⟩,?_⟩
  intro h
  rcases b.members.mp h.1 with (l|i)|r
  · exact (S.y_ne (b.low d l) h.2).elim
  · exact i
  · exact (S.y_ne (b.high d r) h.2.symm).elim

theorem Block.outer (b : S.Block x ds left ins right) :
    d ∈ left ∨ d ∈ right ↔ d ∈ ds ∧ S.h d x ≠ S.y x := by
  constructor
  · rintro (l|r)
    · exact ⟨b.members.mpr (.inl (.inl l)),S.y_ne (b.low d l)⟩
    · exact ⟨b.members.mpr (.inr r),Ne.symm (S.y_ne (b.high d r))⟩
  intro h
  rcases b.members.mp h.1 with (l|i)|r
  · exact .inl l
  · exact (h.2 (b.level d i)).elim
  · exact .inr r

theorem Block.incoming (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds) :
    d ∈ ins ↔ d.val.1 ∉ x :: xs ∧ d.val.2 = x := by
  rw [b.middle,a.mem]
  constructor
  · rintro ⟨⟨past,dest⟩,eq⟩
    refine ⟨past,?_⟩
    rcases mem_cons.mp dest with e|m
    · exact e
    · exact (S.avoid d x (p.earlier past) (p.first m) eq).elim
  · rintro ⟨past,e⟩
    exact ⟨⟨past,mem_cons.mpr (.inl e)⟩,e ▸ S.finish d⟩

theorem Block.surviving (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds) :
    d ∈ left ∨ d ∈ right ↔ d.val.1 ∉ x :: xs ∧ d.val.2 ∈ xs := by
  rw [b.outer,a.mem]
  constructor
  · rintro ⟨⟨past,dest⟩,ne⟩
    refine ⟨past,?_⟩
    rcases mem_cons.mp dest with e|m
    · exact (ne (e ▸ S.finish d)).elim
    · exact m
  · rintro ⟨past,dest⟩
    exact ⟨⟨past,mem_cons_of_mem _ dest⟩,S.avoid d x (p.earlier past) (p.first dest)⟩

end Negami.Graph.SectionDrawing
